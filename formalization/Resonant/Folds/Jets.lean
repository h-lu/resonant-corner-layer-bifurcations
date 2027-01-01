module
public import Resonant.Folds.Dense

@[expose] public noncomputable section
namespace Corner.Folds
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti Physical Nonlinear
open scoped ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 80000
variable {N : ℕ}
variable {B : Base N} {x y : E N} {f g : Field N} {u v w : X B} {h a : ℝ}
variable {φ : Field N} {μ : ℝ} {z : X B}
variable {K U : Set (E N)}
variable {p p' : Y B} {r : X B} {b : ℝ}


abbrev Coeff (N j : ℕ) := E N [×j]→L[ℝ] ℝ
abbrev Full (B : Base N) (l : ℕ) :=
  X B × ((j : Fin (l+1)) → C(↥B.d.closed,Coeff N j.val))

def graph (B : Base N) (l : ℕ) (hf : Smooth B.d.closed f) : Full B l :=
  (restricted B hf,fun j => ⟨fun x => iteratedFDeriv ℝ j.val f x, by
    have hc : ContinuousOn (iteratedFDeriv ℝ j.val f) B.d.closed := fun x hx =>
      ((hf x hx).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt
    exact hc.domRestrict⟩)

def variations (B : Base N) (K : Set (E N)) (l : ℕ) : Submodule ℝ (Full B l) where
  carrier := {v | ∃ f : Field N, ∃ hf : Smooth B.d.closed f, EqOn f 0 (B.d.closed \ K) ∧
    graph B l hf = v}
  zero_mem' := by
    refine ⟨0,fun _ _ => contDiffAt_const,fun _ _ => rfl,?_⟩
    apply Prod.ext
    · ext
      rfl
    · funext i
      apply ContinuousMap.ext
      intro x
      change iteratedFDeriv ℝ i.val (0 : Field N) x = 0
      rw [iteratedFDeriv_zero]
      rfl
  add_mem' := by
    rintro _ _ ⟨f,hf,he,rfl⟩ ⟨g,hg,he',rfl⟩
    refine ⟨f+g,fun x hx => (hf x hx).add (hg x hx),?_,?_⟩
    · exact fun x hx => by simp [he hx,he' hx]
    · apply Prod.ext
      · ext
        rfl
      · funext i
        apply ContinuousMap.ext
        intro x
        exact iteratedFDeriv_add_apply (i := i.val) ((hf x x.2).of_le (by simp))
          ((hg x x.2).of_le (by simp))
  smul_mem' := by
    rintro c _ ⟨f,hf,he,rfl⟩
    refine ⟨c • f,fun x hx => contDiffAt_const.smul (hf x hx),?_,?_⟩
    · exact fun x hx => by simp [he hx]
    · apply Prod.ext
      · ext
        rfl
      · funext i
        apply ContinuousMap.ext
        intro x
        exact iteratedFDeriv_const_smul_apply (a := c) (i := i.val)
          ((hf x x.2).of_le (by simp))

abbrev Jets (B : Base N) (K : Set (E N)) (l : ℕ) := ↥(variations B K l)

instance (B : Base N) (K : Set (E N)) (l : ℕ) : NormedSpace ℝ (Jets B K l) :=
  Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (E := Full B l) (variations B K l)

def forget (B : Base N) (K : Set (E N)) (l : ℕ) : Jets B K l →L[ℝ] X B :=
  (ContinuousLinearMap.fst ℝ _ _).comp (variations B K l).subtypeL

def variation (l : ℕ) (hf : Smooth B.d.closed f) (he : EqOn f 0 (B.d.closed \ K)) :
    Jets B K l := ⟨graph B l hf,f,hf,he,rfl⟩


lemma covers_forget (B : Base N) (K : Set (E N)) (l : ℕ) :
    Covers (B := B) (Z := Jets B K l) (forget B K l) (interior K) := by
  rintro w ⟨f,hf,hs,he⟩
  have hz : EqOn f 0 (B.d.closed \ K) := by
    intro x hx
    have hn : x ∉ tsupport f := fun h => hx.2 (interior_subset (hs h))
    exact (notMem_tsupport_iff_eventuallyEq.mp hn).eq_of_nhds
  exact ⟨variation (B := B) (f := f) l (fun _ _ => hf.contDiffAt) hz,ContinuousMap.ext he⟩

lemma close_graph {l : ℕ} {ε : ℝ} (hf : Smooth B.d.closed f) (hg : Smooth B.d.closed g)
    (h : dist (graph B l hf) (graph B l hg) < ε) : Close B.d l ε f g := by
  rw [dist_eq_norm (E := Full B l)] at h
  intro j hj x hx
  rw [iteratedFDeriv_sub_apply ((hf x hx).of_le (by simp)) ((hg x hx).of_le (by simp))]
  let v := graph B l hf - graph B l hg
  let i : Fin (l+1) := ⟨j,Nat.lt_succ_of_le hj⟩
  exact lt_of_le_of_lt (((v.2 i).norm_coe_le_norm ⟨x,hx⟩).trans
    ((norm_le_pi_norm v.2 i).trans (norm_snd_le v))) h

lemma close_dist {l : ℕ} {ε : ℝ} (hε : 0 < ε) (hf : ContinuousOn f B.d.closed)
    (hg : ContinuousOn g B.d.closed) (h : Close B.d l ε f g) :
    dist (res B hf) (res B hg) < ε := by
  rw [dist_eq_norm,ContinuousMap.norm_lt_iff _ hε]
  intro x
  have h' := h 0 (Nat.zero_le _) x x.2
  rw [norm_iteratedFDeriv_zero] at h'
  exact h'


end Corner.Folds

