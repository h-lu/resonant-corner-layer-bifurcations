module
public import Resonant.Folds.Fredholm
public import Resonant.Continuation.Result

@[expose] public noncomputable section
namespace Corner.Folds
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti Physical Nonlinear
open scoped ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {N : ℕ}
variable {B : Base N} {x y : E N} {f g : Field N} {u v w : X B} {h a : ℝ}
variable {φ : Field N} {μ : ℝ} {z : X B}
variable {K U : Set (E N)}


def Test (B : Base N) (U : Set (E N)) (v : X B) :=
  ∃ f : Field N, ContDiff ℝ ∞ f ∧ tsupport f ⊆ U ∧ ∀ x : B.d.closed, f x = v x

def Supported (U : Set (E N)) (v : X B) :=
  ∃ F : Set (E N), IsClosed F ∧ F ⊆ U ∧ ∀ x : B.d.closed, ↑x ∉ F → v x = 0

lemma Test.supported (hv : Test B U v) : Supported U v := by
  obtain ⟨f,_,hf,h⟩ := hv
  refine ⟨tsupport f,isClosed_tsupport _,hf,fun x hx => ?_⟩
  exact (h x).symm.trans (notMem_tsupport_iff_eventuallyEq.mp hx).eq_of_nhds

lemma atΩ (u : X B) (hx : x ∈ B.d.Ω) : ContinuousAt (extn u) x :=
  (extn_cont u x (subset_closure hx)).continuousAt
    (mem_of_superset (B.ok.isOpen.mem_nhds hx) subset_closure)

lemma extn_off (u : X B) {F : Set (E N)}
    (h : ∀ x : B.d.closed, ↑x ∉ F → u x = 0) (hx : x ∉ F) : extn u x = 0 := by
  unfold extn
  split
  · exact h _ hx
  · rfl

lemma Supported.cont (hu : Supported U u) (hU : U ⊆ B.d.Ω) : Continuous (extn u) := by
  obtain ⟨F,hF,hsub,h⟩ := hu
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ F
  · exact atΩ _ (hU (hsub hx))
  · apply continuousAt_const.congr
    exact (hF.isOpen_compl.eventually_mem hx).mono fun _ ht => (extn_off u h ht).symm

lemma approx_test (hU : U ⊆ B.d.Ω) (hu : Supported U u) : u ∈ closure {v | Test B U v} := by
  have hc := hu.cont hU
  obtain ⟨F,hF,hsub,h⟩ := hu
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨g,hg,hg',hs⟩ := Continuous.exists_contDiff_approx ⊤ hc
    (ε := fun _ => ε/2) continuous_const (fun _ => half_pos hε)
  refine ⟨res B hg.continuous.continuousOn,⟨g,hg,?_,fun _ => rfl⟩,
    lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  · refine Subset.trans (closure_minimal (hs.trans ?_) hF) hsub
    intro x hx
    by_contra hn
    exact hx (extn_off u h hn)
  · rw [dist_comm,ContinuousMap.dist_le (half_pos hε).le]
    intro x
    have hh := hg' x
    rw [extn_eq _ x.property] at hh
    exact hh.le

lemma close_test (hU : U ⊆ B.d.Ω) (hu : Supported U u)
    (l : X B → ℝ) (hc : Continuous l) (hz : ∀ v, Test B U v → l v = 0) : l u = 0 :=
  (isClosed_eq hc continuous_const).closure_subset_iff.mpr (fun v hv => hz v hv)
    (approx_test hU hu)

lemma divide_test (hU : U ⊆ B.d.Ω) (hu : Supported U u)
    (hq : ∀ x : B.d.closed, ↑x ∈ U → w x ≠ 0) :
    ∃ v : X B, Supported U v ∧ w*v = u := by
  obtain ⟨F,hF,hsub,h⟩ := hu
  let v : Field N := extn u / extn w
  have hc : Continuous v := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ F
    · have hΩ := hU (hsub hx)
      exact (atΩ u hΩ).div (atΩ w hΩ)
        (by rw [extn_eq w (subset_closure hΩ)]; exact hq _ (hsub hx))
    · apply (continuousAt_const (y := (0:ℝ))).congr
      filter_upwards [hF.isOpen_compl.mem_nhds hx] with y hy
      simp [v,extn_off u h hy]
  refine ⟨res B hc.continuousOn,⟨F,hF,hsub,fun x hx => ?_⟩,?_⟩
  · change v x = 0
    simp [v,extn_off u h hx]
  · ext x
    change w x * v x = u x
    simp only [v,Pi.div_apply,extn_eq _ x.property]
    by_cases hx : ↑x ∈ F
    · exact mul_div_cancel₀ _ (hq x (hsub hx))
    · simp [h x hx]

lemma cancel_gap (hU : U ⊆ B.d.Ω)
    (hq : ∀ x : B.d.closed, ↑x ∈ U → w x ≠ 0)
    (l : X B → ℝ) (hc : Continuous l) (hz : ∀ v, Test B U v → l (w*v) = 0)
    (hu : Supported U u) : l u = 0 := by
  obtain ⟨v,hv,rfl⟩ := divide_test hU hu hq
  exact close_test hU hv (fun v => l (w*v)) (hc.comp (continuous_const.mul continuous_id)) hz

lemma detect (hU : U ⊆ B.d.Ω) (ho : IsOpen U)
    (hz : ∀ v, Test B U v → pair B u v = 0) :
    ∀ x : B.d.closed, ↑x ∈ U → u x = 0 := by
  intro x hx
  obtain ⟨f,hf,_,hf',_,hf1⟩ := exists_contDiff_tsupport_subset (n := ⊤) (ho.mem_nhds hx)
  let b := res B hf'.continuous.continuousOn
  have h : Supported U (b * (b*u)) := by
    refine ⟨tsupport f,isClosed_tsupport _,hf,fun y hy => ?_⟩
    have he : b y = 0 := (notMem_tsupport_iff_eventuallyEq.mp hy).eq_of_nhds
    rw [ContinuousMap.mul_apply,he,zero_mul]
  have hp := close_test hU h _ (pair B u).continuous hz
  rw [← pair_mul] at hp
  have he : b*u = 0 := by_contra fun hn => (pair_pos hn).ne' hp
  have he' := DFunLike.congr_fun he x
  simpa [show b x = 1 from hf1] using he'



lemma test_L (hU : U ⊆ B.d.Ω) (hv : Test B U v) (a : ℝ) (u : X B) :
    ∃ t : X B, Supported U t ∧ L a u v = S B t := by
  obtain ⟨f,hf,hs,he⟩ := hv
  have hc : ClassicalField B.d f := by
    refine ⟨fun _ _ => hf.contDiffAt.of_le (by simp),?_⟩
    intro x hx ν _
    have hn : x ∉ tsupport f := fun h => hx.2 (by rw [B.ok.isOpen.interior_eq]; exact hU (hs h))
    rw [(notMem_tsupport_iff_eventuallyEq.mp hn).fderiv_eq]
    simp
  let r := res B (f := -Lap f) (lap_cont hc.1).neg
  refine ⟨a • r + (2:ℝ) • ((u-mean B)*v),⟨tsupport f,isClosed_tsupport _,hs,?_⟩,?_⟩
  · intro x hx
    have h := notMem_tsupport_iff_eventuallyEq.mp hx
    have hv : v x = 0 := (he x).symm.trans h.eq_of_nhds
    have hr : r x = 0 := by
      change -Lap f x = 0
      rw [UC.lap_congr h,UC.lap (u := 0) contDiffAt_const]
      have h₀ (i : Fin N) : UC.D i 0 = (0 : Field N) := by ext; simp [UC.D]
      simp [h₀]
    simp [hv,hr]
  · rw [L_explicit,D_classical _ hc he,map_add,map_smul,map_smul]

end Corner.Folds

