module
public import Resonant.Cluster.SpatialRise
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

variable (L₁ : Y →L[ℝ] ℝ)
    (C : Patch β U R (fun i => L₁ (θ i)) S₀ mode δ T₀ D₀) (E : Setting β U c)
include C E

lemma Patch.rest_fields (hw : Fields R θ flat n j f₀) :
    Fields R θ flat n j (fun i y => rest β (T₀ i (L₁ y)) (f₀ i y)) := by
  have hv := ((C.get_path n).pre (σ := θ) L₁).app hw.base
  exact hw.sub (field_frame (A₀ := fun i y => T₀ i (L₁ y))
    (fun l => (C.spatial E n j l).pre (σ := θ) L₁) hv)

lemma Patch.inverse_fields (hw : Fields R θ flat n j f₀) :
    Fields R θ flat n (j+1) (fun i y =>
      (flow β U c mode (R.h i) (T₀ i) (D₀ i) (L₁ y)).inv (f₀ i y)) := by
  have step (l : ℕ) (hl : Fields R θ flat n l f₀)
      (hu : Fields R θ flat n l (fun i y =>
        (flow β U c mode (R.h i) (T₀ i) (D₀ i) (L₁ y)).inv (f₀ i y))) :
      Fields R θ flat n (l+1) (fun i y =>
        (flow β U c mode (R.h i) (T₀ i) (D₀ i) (L₁ y)).inv (f₀ i y)) := by
    have hg := field_left (Patch.rest_fields L₁ C E
      (field_left hl (square_fields β R θ n l))) (density_fields β R θ n l)
    apply rise E mode L₁ C.time hu hg
    filter_upwards [C.near] with i hi
    filter_upwards [L₁.continuous.continuousAt.eventually hi] with y hy
    have hq := (Selected.gap hy).solves (β.square * f₀ i y)
    rw [zero_smul,add_zero] at hq
    exact hq
  induction j with
  | zero => exact step 0 hw ((((C.flows E).inv n).pre (σ := θ) L₁).app hw.base).spatial
  | succ j ih => exact step _ hw (ih (hw.change fun hx => hx.down))

end Corner.Cluster
