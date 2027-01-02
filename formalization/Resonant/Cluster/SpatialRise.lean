module
public import Resonant.Cluster.SpatialSum
@[expose] public noncomputable section
namespace Corner.Cluster
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Nonlinear Folds Reduce
variable {N k n m : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u v w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k}
variable {β : Weight B}
variable {A : Spectrum β U h} {T : Frame B k} {D : MatrixR k}
open Away Isolate
variable {ι : Type} {R : Regime ι} {H Λ δ : ι → ℝ}
    {V W Q : ι → X B} {F : ι → Frame B k} {M : ι → MatrixR k} {flat : Bool}
variable {l : ι → Levels k}
open Mixed Crossing
open RankOne (boxes boxes_fst boxes_small boxes_iff boxed narrow narrow_iff narrowed narrow_var shrink_fst inv_power)
open LogBounds (ref)
variable {L d : ℝ} {τ : ι → ℝ}
variable {mode : Bool} {S₀ : ι → Set ℝ} {T₀ : ι → ℝ → Frame B k} {D₀ : ι → ℝ → MatrixR k}
variable {P₀ : ι → ℝ → System B k} {ζ : ι → ComplexAmp k} {ξ₀ : ι → E k} {σ : ι → ℝ}
variable {L₀ : ℝ} {κ : Type} {π : κ → ι} {R' : Regime κ}
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {θ : ι → Y} {j : ℕ} {f₀ g₀ : ι → Y → X B} {V₀ : ι → Y → E k} {A₀ : ι → Y → Frame B k}

lemma rise (E : Setting β U c) (mode : Bool) (L : Y →L[ℝ] ℝ)
    (ht : Tendsto (fun i => L (θ i)) R.l (𝓝 0))
    (hf : Fields R θ flat n j f₀) (hg : Fields R θ flat n j g₀)
    (he : ∀ᶠ i in R.l, ∀ᶠ y in 𝓝 (θ i), let h := tick mode (R.h i) (L y)
      Acts h (ref B U h) (f₀ i y) (g₀ i y)) :
    Fields R θ flat n (j+1) f₀ := by
  have hp := (E.fields mode ht n j).pre (σ := θ) L
  have hi := (inverse_tick mode ht n).pre (σ := θ) L
  have hh := field_left hf ((field_one B R θ n j).sub hp)
  apply (hh.add (hg.smul hi)).gain.congr
  filter_upwards [he,E.near_tick mode ht] with i ha hb
  filter_upwards [ha,L.continuous.continuousAt.eventually hb] with y hy h
  have hx := h.1.pos
  have hw : Forced (pot (tick mode (R.h i) (L y) ^ 3) (ref B U (tick mode (R.h i) (L y))))
      (f₀ i y) ((tick mode (R.h i) (L y) ^ 2)⁻¹ • g₀ i y) := by
    rw [acts_iff hx,smul_inv_smul₀ (sq_pos_of_pos hx).ne']
    exact hy
  exact hw.symm

namespace Patch
variable (C : Patch β U R τ S₀ mode δ T₀ D₀) (E : Setting β U c)
include C E

lemma spatial (n j : ℕ) (l : Fin k) :
    Fields R τ false n j (fun i t => T₀ i t (axis l)) := by
  induction j generalizing l with
  | zero => exact ((C.frame n).app (Run.const R τ n (axis l))).spatial
  | succ j ih =>
    have hv := field_frame (A₀ := T₀) ih ((C.block n).app (Run.const R τ n (axis l)))
    apply rise E mode (ContinuousLinearMap.id ℝ ℝ) C.time (ih l)
      (field_left hv (density_fields β R τ n j))
    exact C.near.mono fun _ hi => hi.mono fun _ ht => Selected.inv ht _

lemma basis_fields (n j : ℕ) (l : Fin k) :
    Fields R τ false n j
      (fun i t => put (T₀ i t) (factor c mode (R.h i) t) (axis l)) :=
  (C.spatial E n j l).smul (E.factor_path mode C.time n).2
end Patch


end Corner.Cluster
