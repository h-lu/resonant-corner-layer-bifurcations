module
public import Resonant.Cluster.Sources
public import Resonant.Mixed.Solve
public import Resonant.Cluster.System
public import Resonant.Cluster.OperatorCost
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

lemma comp_path {E₁ E₂ E₃ Y : Type}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {σ : ι → Y} {f : ι → Y → E₂ →L[ℝ] E₃} {g : ι → Y → E₁ →L[ℝ] E₂}
    (hf : Path R σ false n f) (hg : Path R σ flat n g) :
    Path R σ flat n (fun i x => (f i x).comp (g i x)) :=
  hf.bilin hg (ContinuousLinearMap.compL ℝ E₁ E₂ E₃) fun h₁ h₂ => comp_cost h₁ h₂

namespace Patch
variable (C : Patch β U R τ S₀ mode δ T₀ D₀) (E : Setting β U c)
include C

lemma get_path (n : ℕ) : Path R τ false n (fun i t => get β k (T₀ i t)) :=
  (C.frame n).clm (W := X B →L[ℝ] E k) (get β k)

lemma rest_path (n : ℕ) : Path R τ false n (fun i t => rest β (T₀ i t)) :=
  (Run.const R τ n (ContinuousLinearMap.id ℝ (X B))).sub (comp_path (C.frame n) (C.get_path n))

lemma alter_path (n : ℕ) : Path R τ false n (fun i t => alter β (T₀ i t) (D₀ i t) 0) :=
  ((C.rest_path n).smul (Run.const R τ n (0:ℝ))).add (comp_path (C.frame n)
    (comp_path ((C.block n).sub (Run.const R τ n (ContinuousLinearMap.id ℝ (E k)))) (C.get_path n)))

lemma rhs_path (n : ℕ) :
    Path R τ false n (fun i t => rhs β (tick mode (R.h i) t)) :=
  (Run.const R τ n (ContinuousLinearMap.mul ℝ (X B) β.density)).smul (inverse_tick mode C.time n)

include E

lemma shift_path (n : ℕ) :
    Path R τ false n (fun i t => shift β (tick mode (R.h i) t) (clockRef B U mode (R.h i) t)
      (T₀ i t) (D₀ i t) 0) := by
  have hm := ((Run.const R τ n (1:X B)).sub (E.fields mode C.time n 0).base).clm (W := Op B)
    (ContinuousLinearMap.mul ℝ (X B))
  exact (Run.const R τ n (ContinuousLinearMap.id ℝ (X B))).sub (comp_path
    (Run.const R τ n (S B)) (hm.add (comp_path (C.rhs_path n) (C.alter_path n))))

lemma green_path (n : ℕ) :
    Path R τ false n (fun i t => green β (tick mode (R.h i) t) (clockRef B U mode (R.h i) t)
      (T₀ i t) (D₀ i t) 0) := by
  have hr := C.regular E
  have hi := (C.shift_path E n).inverse (hr.sep.mono fun _ hh => hh.invertible) hr.inverse_cost
  exact comp_path hi (comp_path (Run.const R τ n (S B)) (comp_path (C.rhs_path n) (C.rest_path n)))

lemma right_path (n : ℕ) :
    Path R τ false n (fun i t => right β (tick mode (R.h i) t) (clockRef B U mode (R.h i) t)
      (T₀ i t) (D₀ i t)) :=
  comp_path (C.green_path E n) (Run.const R τ n (ContinuousLinearMap.mul ℝ (X B) β.square))
end Patch


end Corner.Cluster
