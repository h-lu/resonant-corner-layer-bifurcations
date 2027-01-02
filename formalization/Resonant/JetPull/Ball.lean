module
public import Resonant.Mixed.Trace
public import Resonant.Mixed.Reference
public import Resonant.Isolate.Drift

@[expose] public noncomputable section
namespace Corner.JetPull
open Set Filter Topology Metric MeasureTheory TopologicalSpace Away Mixed Isolate
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 430000
variable {ι X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {x y : X} {f : X → Y} {R : Regime ι} {a w : ι → X} {F : ι → X → Y} {G : ι → Y → Z}
  {n k : ℕ} {b : Bool} {M r h : ℝ}

def second (f : X → Y) := fderiv ℝ (fderiv ℝ f)

lemma remainder (hh : 0 ≤ h)
    (hs : ∀ z ∈ closedBall x h, ContDiffAt ℝ ∞ f z)
    (hb : ∀ z ∈ closedBall x h, ‖second f z‖ ≤ M) (hy : y ∈ closedBall x h) :
    ‖f y - f x - fderiv ℝ f x (y-x)‖ ≤ M * h * ‖y-x‖ := by
  have hx := mem_closedBall_self (x := x) hh
  have hc := convex_closedBall x h
  apply hc.norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ)
    (fun z hz => (hs _ hz).differentiableAt (by simp)) _ hx hy
  intro z hz
  refine le_trans (hc.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fderiv ℝ f)
    (fun w hw => ((hs w hw).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))
    hb hx hz) (mul_le_mul_of_nonneg_left ?_ ((norm_nonneg (second f x)).trans (hb _ hx)))
  rwa [← dist_eq_norm,← mem_closedBall]

lemma gradient_bound (hh : 0 < h) (hr : 0 ≤ r) (ht : r ≤ h)
    (hs : ∀ z ∈ closedBall x h, ContDiffAt ℝ ∞ f z)
    (hv : ∀ z ∈ closedBall x h, ‖f z‖ ≤ r^2)
    (hb : ∀ z ∈ closedBall x h, ‖second f z‖ ≤ M) :
    ‖fderiv ℝ f x‖ ≤ (2 + M)*r := by
  have hx := mem_closedBall_self (x := x) hh.le
  have hp := (norm_nonneg (second f x)).trans (hb _ hx)
  rcases hr.eq_or_lt with hr|hr
  · subst r
    have he : f =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [closedBall_mem_nhds x hh] with z hz
      simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),norm_le_zero_iff] using hv z hz
    rw [he.fderiv_eq,fderiv_const_apply,norm_zero,mul_zero]
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun u hu => ?_
  have hy : ‖x+r • u - x‖ = r := by
    rw [add_sub_cancel_left,norm_smul,hu,mul_one,Real.norm_of_nonneg hr.le]
  have hz : x+r • u ∈ closedBall x r := by rw [mem_closedBall,dist_eq_norm,hy]
  have hi := closedBall_subset_closedBall (x := x) ht
  have he := remainder hr.le (fun _ hw => hs _ (hi hw)) (fun _ hw => hb _ (hi hw)) hz
  have ha := (norm_sub_le (f (x+r • u)) (f x)).trans (add_le_add (hv _ (hi hz)) (hv _ hx))
  have hj := norm_sub_norm_le (fderiv ℝ f x (x+r • u - x)) (f (x+r • u)-f x)
  rw [norm_sub_rev] at he
  have hk := add_le_add (hj.trans he) ha
  rw [hy,add_sub_cancel_left,map_smul,norm_smul,Real.norm_of_nonneg hr.le] at hk
  apply le_of_mul_le_mul_left _ hr
  linarith only [hk]

end Corner.JetPull
