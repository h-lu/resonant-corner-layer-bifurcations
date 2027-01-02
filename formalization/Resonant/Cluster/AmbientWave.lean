module
public import Resonant.Cluster.AmbientFlat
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
variable {ι : Type} {R : Regime ι} {Λ δ : ι → ℝ}
    {V W Q : ι → X B} {F : ι → Frame B k} {M : ι → MatrixR k} {flat : Bool}
variable {l : ι → Levels k}
open Mixed Crossing
open RankOne (boxes boxes_fst boxes_small boxes_iff boxed narrow narrow_iff narrowed narrow_var shrink_fst inv_power)
open LogBounds (ref)
variable {L d : ℝ} {τ : ι → ℝ}
variable {mode : Bool} {S₀ : ι → Set ℝ} {T₀ : ι → ℝ → Frame B k} {D₀ : ι → ℝ → MatrixR k}
variable {P₀ : ι → ℝ → System B k} {ζ : ι → ComplexAmp k} {ξ₀ : ι → E k} {σ : ι → ℝ}
variable {L₀ P Q₀ : ℝ} {e₀ : ι → ℝ → Fin k → Field N} {Z₀ : ι → ℝ → ComplexAmp k → E N → ℂ}
    {Y₀ : ι → ChartData B k}
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {θ : ι → Y} {v₀ : ι → E N}
    {f₀ : ι → Y → X B} {g₀ : ι → Y × E N → ℝ}
    {A₀ : ChartData B k} {ζ₀ : ComplexAmp k} {b₀ : ℝ}
variable (C : Controlled β U c R τ S₀ mode δ T₀ D₀ d L L₀ Y₀)
include C

omit C in
lemma combine {z : ι → Y → ℂ}
    (hr : Path R θ false n (fun i t => (z i t).re))
    (hi : Path R θ false n (fun i t => (z i t).im)) : Path R θ false n z := by
  let L : ℝ →L[ℝ] ℂ := Complex.I • Complex.ofRealCLM
  apply ((hr.clm Complex.ofRealCLM).add (hi.clm L)).congr
  refine Eventually.of_forall fun i => Eventually.of_forall fun t => ?_
  change z i t = (z i t).re + Complex.I * ((z i t).im:ℂ)
  rw [mul_comm,Complex.re_add_im]

omit C in
lemma inside_two (hz : ∀ᶠ i in R.l, ‖ζ i‖ ≤ 2 * R.h i ^ L) : Inside R L ζ :=
  (hz.and R.pos).mono fun i hi => hi.1.trans (mul_le_mul_of_nonneg_right
    (by norm_num) (Real.rpow_nonneg hi.2.le _))

namespace Controlled
variable (hz : ∀ᶠ i in R.l, ‖ζ i‖ ≤ 2 * R.h i ^ L)
include hz

lemma complex_output (n : ℕ) :
    Path R (atPair τ ζ) false n (fun i => Function.uncurry (Y₀ i).graphC.G) := by
  apply ((C.driven.approach (inside_two hz)).output n).congr
  refine Eventually.of_forall fun i => Eventually.of_forall fun x => ?_
  change ((Y₀ i).sys x.1).GC (Y₀ i).scale x.2 = _
  rw [C.traced.sys,C.traced.scale]
  rfl

lemma trace_near :
    ∀ᶠ i in R.l, ∀ᶠ p in 𝓝 (atPair τ ζ i),
      TraceAt β (δ i) (Y₀ i) p.1 (3 * R.h i ^ L) ∧ ‖p.2‖ < 3 * R.h i ^ L := by
  filter_upwards [C.traced.near,hz,R.pos] with i ht hi hp
  have hh := hi.trans_lt (mul_lt_mul_of_pos_right (by norm_num : (2:ℝ) < 3)
    (Real.rpow_pos_of_pos hp L))
  have hc : ContinuousAt (fun p : ℝ × ComplexAmp k => ‖p.2‖) (atPair τ ζ i) := continuousAt_snd.norm
  exact (continuousAt_fst.eventually ht).and (hc.eventually (gt_mem_nhds hh))

lemma complex_spatial (hy : ∀ᶠ i in R.l, v₀ i ∈ B.d.closed) (n : ℕ) :
    Path R (fun i => (atPair τ ζ i,v₀ i)) false n (fun i => spatialC (Y₀ i)) := by
  have hq := C.patch.correction_fields C.setting (C.driven.approach (inside_two hz)) n n
  apply combine
  · apply joint_at hq.1 hy
    filter_upwards [C.trace_near hz] with i hi
    filter_upwards [hi] with p hp
    have he := hp.1.parts_re hp.2
    rw [C.traced.sys,C.traced.scale] at he
    exact he
  · apply joint_at hq.2 hy
    filter_upwards [C.trace_near hz] with i hi
    filter_upwards [hi] with p hp
    have he := hp.1.parts_im hp.2
    rw [C.traced.sys,C.traced.scale] at he
    exact he
end Controlled


end Corner.Cluster
