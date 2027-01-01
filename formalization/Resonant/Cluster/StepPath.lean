module
public import Resonant.Cluster.Motion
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
variable {K : ι → Correction B k} {σ : ι → ℝ}
variable {X₀ : ι → ℝ → Step B k}
lemma Seeds.paths (C : Seeds β U R F M l L) (E : Setting β U c)
    (hd : Admissible β R (start β U R F M l) d) :
    ∀ᶠ p in atTop, ∀ n, Path (boxes R p) Prod.snd false n
      (fun i => correction β U R F (start β U R F M l) d i.1) := by
  have hk : Cost R false (start β U R F M l) := C.centers.correct_cost
  have ht := window_limit hk C.centers.frame (inv_power R d) (E.change_flat (narrow_var R)) hd
  filter_upwards [ht,eventually_gt_atTop (0:ℝ)] with p hp h n
  have hz := E.change_path (boxes_small R h) n
  exact delta_path (boxed hk p) (boxed C.centers.frame p) (Cost.power (boxes R p) d)
    (inv_power (boxes R p) d) hz hp

lemma step_fst (hx : Path R τ false n X₀) :
    Path R τ false n (fun i t => (X₀ i t).1) := by
  have h₁ := hx.clm (W := Frame B k) (ContinuousLinearMap.fst ℝ (Frame B k) (MatrixR k))
  exact h₁

lemma step_snd (hx : Path R τ false n X₀) :
    Path R τ false n (fun i t => (X₀ i t).2) := by
  have h₁ := hx.clm (W := MatrixR k) (ContinuousLinearMap.snd ℝ (Frame B k) (MatrixR k))
  exact h₁


end Corner.Cluster
