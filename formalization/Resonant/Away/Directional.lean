module
public import Resonant.Away.Model
public import Resonant.Reduce.Real
public import Resonant.Zoom.Bounds
public import Resonant.NormalODE.Tensor

@[expose] public noncomputable section
namespace Corner.Away
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open Physical Nonlinear Folds Up
variable {ι : Type} {R : Regime ι} {n k : ℕ} {b : Bool} {B : Base N}
    {u v w f g : ι → X B} {c : ι → ℝ}
open Reduce
variable {F : ι → Field N} {φ : Field N} {z : X B}


def trace (B : Base N) (φ : Field N) : X B :=
  if h : Smooth B.d.closed φ then restricted B h else 0

lemma trace_eq (B : Base N) (h : Smooth B.d.closed φ) : Realizes B φ (trace B φ) := by
  unfold trace
  rw [dite_eq_left h]
  exact fun _ => rfl

def dir (φ : Field N) (j : Fin N) := Flatten.D φ (standard j)

lemma dir_smooth (h : Smooth d.closed φ) (j : Fin N) : Smooth d.closed (dir φ j) :=
  fun _ hx => Zoom.D_inf (h _ hx) _

lemma trace_grad (hs : Smooth B.d.closed φ) (h : Realizes B φ z) :
    Grad z (fun j => trace B (dir φ j)) := by
  intro x hx
  have he : extn z =ᶠ[𝓝 x] φ := by
    filter_upwards [B.ok.isOpen.eventually_mem hx] with y hy
    rw [extn_eq _ (subset_closure hy)]
    exact (h _).symm
  refine ⟨((hs _ (subset_closure hx)).differentiableAt (by simp)).congr_of_eventuallyEq he,?_⟩
  intro j
  rw [Flatten.D,he.fderiv_eq,extn_eq _ (subset_closure hx)]
  exact trace_eq B (dir_smooth hs j) ⟨x,subset_closure hx⟩

lemma dir_norm (h : ContDiffAt ℝ ∞ φ x) (n : ℕ) (j : Fin N) :
    ‖iteratedFDeriv ℝ n (dir φ j) x‖ ≤
      ‖(ContinuousLinearMap.apply ℝ ℝ (standard j) : (E N →L[ℝ] ℝ) →L[ℝ] ℝ)‖ *
      ‖iteratedFDeriv ℝ (n+1) φ x‖ := by
  let L : (E N →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (standard j)
  change ‖iteratedFDeriv ℝ n (L ∘ fderiv ℝ φ) x‖ ≤ _
  rw [L.iteratedFDeriv_comp_left (h.fderiv_right (m := ∞) (by simp)) (by simp),
    ← norm_iteratedFDeriv_fderiv]
  exact L.norm_compContinuousMultilinearMap_le _

lemma clm_norm (T : E N →L[ℝ] ℝ) : ‖T‖ ≤ ∑ j, ‖T (standard j)‖ := by
  apply T.opNorm_le_bound (by positivity)
  intro v
  have he : ∑ j, v j • standard j = v := NormalODE.decompose _
  conv_lhs => rw [← he,map_sum]
  rw [Finset.sum_mul]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [map_smul,norm_smul,mul_comm]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v j) (norm_nonneg _)

lemma full_norm (h : ContDiffAt ℝ ∞ φ x) (n : ℕ) :
    ‖iteratedFDeriv ℝ (n+1) φ x‖ ≤ ∑ j, ‖iteratedFDeriv ℝ n (dir φ j) x‖ := by
  rw [← norm_iteratedFDeriv_fderiv]
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m => ?_
  rw [Finset.sum_mul]
  refine (clm_norm _).trans (Finset.sum_le_sum fun j _ => ?_)
  have ht := (iteratedFDeriv ℝ n (dir φ j) x).le_opNorm m
  let L : (E N →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (standard j)
  change ‖iteratedFDeriv ℝ n (L ∘ fderiv ℝ φ) x m‖ ≤ _ at ht
  rw [L.iteratedFDeriv_comp_left (h.fderiv_right (m := ∞) (by simp)) (by simp)] at ht
  exact ht


def Spatial (R : Regime ι) (b : Bool) (d : Data N) (n : ℕ) (F : ι → Field N) :=
  ∃ A : ι → ℝ, Rate R b A ∧ ∀ᶠ i in R.l, ∀ x ∈ d.closed, ‖iteratedFDeriv ℝ n (F i) x‖ ≤ A i

lemma Spatial.dir_bound (hs : ∀ᶠ i in R.l, Smooth B.d.closed (F i))
    (h : Spatial R b B.d (n+1) F) (j : Fin N) :
    Spatial R b B.d n (fun i => dir (F i) j) := by
  obtain ⟨A,hA,ha⟩ := h
  let L : (E N →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (standard j)
  have hn : ∀ᶠ i in R.l, 0 ≤ A i := by
    obtain ⟨x,hx⟩ := B.ok.interior_nonempty
    exact ha.mono fun i hi => (norm_nonneg _).trans (hi _ (subset_closure hx))
  refine ⟨_,(Rate.const R (norm_nonneg L)).prod hA hn,?_⟩
  filter_upwards [hs,ha] with i hi hi' x hx
  exact (dir_norm (hi _ hx) n j).trans (mul_le_mul_of_nonneg_left (hi' _ hx) (norm_nonneg L))

lemma Spatial.cost (hb : Spatial R b B.d 0 F)
    (he : ∀ᶠ i in R.l, Realizes B (F i) (u i)) : Cost R b u := by
  obtain ⟨A,hA,ha⟩ := hb
  apply Cost.of_le hA
  filter_upwards [ha,he] with i hi hi'
  obtain ⟨x,hx⟩ := B.ok.interior_nonempty
  rw [ContinuousMap.norm_le _ ((norm_nonneg _).trans (hi _ (subset_closure hx)))]
  intro y
  rw [← hi' y]
  simpa only [norm_iteratedFDeriv_zero] using hi y y.2

lemma Jets.of_spatial (hs : ∀ᶠ i in R.l, Smooth B.d.closed (F i))
    (he : ∀ᶠ i in R.l, Realizes B (F i) (u i)) (hb : ∀ j, Spatial R b B.d j F) (n : ℕ) :
    Jets R b n u := by
  induction n generalizing F u with
  | zero => exact (hb 0).cost he
  | succ n ih =>
    refine ⟨(hb 0).cost he,fun j i => trace B (dir (F i) j),(hs.and he).mono fun _ hi =>
      trace_grad hi.1 hi.2,fun j => ?_⟩
    exact ih (F := fun i => dir (F i) j) (hs.mono fun _ hi => dir_smooth hi j)
      (hs.mono fun _ hi => trace_eq B (dir_smooth hi j)) (fun k => (hb (k+1)).dir_bound hs j)


lemma Jets.spatial (hu : Jets R b n u) (hs : ∀ᶠ i in R.l, Smooth B.d.closed (F i))
    (he : ∀ᶠ i in R.l, Realizes B (F i) (u i)) : Spatial R b B.d n F := by
  induction n generalizing F u with
  | zero =>
    refine ⟨_,hu.value,?_⟩
    filter_upwards [he] with i hi x hx
    rw [norm_iteratedFDeriv_zero]
    exact (congrArg norm (hi ⟨x,hx⟩)).le.trans ((u i).norm_coe_le_norm _)
  | succ n ih =>
    obtain ⟨_,p,hp,hq⟩ := hu
    have hj j : Spatial R b B.d n (fun i => dir (F i) j) := by
      refine ih (hq j) (hs.mono fun _ hi => dir_smooth hi _) ?_
      filter_upwards [hs,he,hp] with i hi hi' hi''
      have eq := congrFun (hi''.unique (trace_grad hi hi')) j
      change p j i = _ at eq
      rw [eq]
      exact trace_eq _ (dir_smooth hi _)
    choose A hA ha using hj
    have h (s : Finset (Fin N)) : Rate R b (fun i => ∑ j ∈ s, A j i) := by
      induction s using Finset.induction_on with
      | empty =>
        simpa only [Finset.sum_empty,Cost,norm_zero] using Cost.zero (Y := ℝ) R b
      | @insert j s hj ih =>
        simp only [Finset.sum_insert hj]
        exact (hA j).add ih
    refine ⟨_,h Finset.univ,?_⟩
    filter_upwards [hs,eventually_all.mpr ha] with i hi hi' x hx
    exact (full_norm (hi _ hx) n).trans (Finset.sum_le_sum fun j _ => hi' j _ hx)

lemma Spatial.flat (h : Spatial R true d n F) (K : ℝ) :
    ∀ᶠ i in R.l, ∀ x ∈ d.closed, ‖iteratedFDeriv ℝ n (F i) x‖ ≤ R.h i ^ K := by
  obtain ⟨a,ha,he⟩ := h
  exact ((ha K).and he).mono fun _ hi x hx => (hi.2 x hx).trans hi.1

end Corner.Away
