module
public import Resonant.RayForm.Ray

@[expose] public noncomputable section
namespace Corner.RayForm
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 470000
variable {V f g w φ : Line} {v : Normal} {r s t a b c h q M L R δ ε γ : ℝ}
  {n : ℕ} {j : LineJet}
open Physical Outside Compression Velocity
variable {N : ℕ} {d : Data N} {D : Set (E N)} {x y : E N} {T : Collar d}
  {u ψ : Field N} {U : Family N} {χ η : Line} {B C A c₀ l : ℝ}
variable {ρ : ℝ} {k : Line}
open NormalGap
variable {W : Coeff N} {P Q : Line} {K H : ℝ}
open Decay

def total (f : Line) := ∫ t, f t ^ 2

lemma dilation (hf : Continuous f) (he : Exponential f) (hq : 0 < q) :
    Sized d (Corner.Dilation.scale q f) (total f) := by
  have hc : Continuous (Corner.Dilation.scale q f) :=
    continuous_const.mul (hf.comp (continuous_const.mul continuous_id))
  exact Sized.of_global hc (Corner.Dilation.mem hq (he.mem hf)) (Corner.Dilation.square hq f).le

lemma weighted (hf : Continuous f) (he : Exponential f) (hp : Major P) (hq : 0 < q) :
    Sized d (fun t => P (q*t) * Corner.Dilation.scale q f t) (total (fun t => P t * f t)) := by
  have ht := dilation (d := d) (show Continuous (fun t => P t * f t) from hp.cont.mul hf)
    (he.swap hp.growth) hq
  convert ht using 2
  unfold Corner.Dilation.scale
  ring

lemma base (hv : Calibrated v) (hd : Geometry d) (hy : y ∈ d.surface) (hh : 0 < h) :
    Sized d (bare v d h y) 1 :=
  Sized.of_global (bare_cont hv hd hy _) (bare_mem hv hd hy hh) (bare_mass hv hd hy hh).le

lemma weighted_base (hv : Calibrated v) (hd : Geometry d) (hy : y ∈ d.surface)
    (hh : 0 < h) (hp : Major P) :
    Sized d (fun r => P (Zoom.root d y / h * r) * bare v d h y r)
      (total (fun t => P t * v.φ t)) := by
  rw [bare_eq hd hy h]
  exact weighted hv.smooth.continuous hv.tail.value hp (div_pos (root_pos hd hy) hh)

lemma smooth_base (hv : Calibrated v) (hd : Geometry d) (hy : y ∈ d.surface) (h : ℝ) :
    ContDiff ℝ ∞ (bare v d h y) := by
  rw [bare_eq hd hy h]
  exact contDiff_const.mul (hv.smooth.comp (contDiff_const.mul contDiff_id))

lemma base_slope (hv : Calibrated v) (hd : Geometry d) (hy : y ∈ d.surface) (hh : 0 < h)
    (r : ℝ) : h * deriv (bare v d h y) r =
      Zoom.root d y * Corner.Dilation.scale (Zoom.root d y / h) (deriv v.φ) r := by
  rw [bare_eq hd hy h,Corner.Dilation.derivative (hv.smooth.differentiable (by simp))]
  dsimp only
  rw [← mul_assoc,mul_div_cancel₀ _ hh.ne']

lemma slope (hv : Calibrated v) (hd : Geometry d) (hy : y ∈ d.surface) (hh : 0 < h)
    (hb : Scales d B) :
    Sized d (fun r => h * deriv (bare v d h y) r) (B^2 * total (deriv v.φ)) := by
  simp_rw [base_slope hv hd hy hh]
  have ht := dilation (d := d) (hv.smooth.continuous_deriv (by simp)) hv.tail.slope
    (div_pos (root_pos hd hy) hh)
  exact (ht.scale _).mono (mul_le_mul_of_nonneg_right (root_bound hd hb hy) ht.pos)

lemma weighted_slope (hv : Calibrated v) (hd : Geometry d) (hy : y ∈ d.surface)
    (hh : 0 < h) (hb : Scales d B) (hp : Major P) :
    Sized d (fun r => P (Zoom.root d y / h * r) * (h * deriv (bare v d h y) r))
      (B^2 * total (fun t => P t * deriv v.φ t)) := by
  have ht := weighted (d := d) (hv.smooth.continuous_deriv (by simp)) hv.tail.slope hp
    (div_pos (root_pos hd hy) hh)
  simp_rw [base_slope hv hd hy hh,mul_left_comm _ (Zoom.root d y)]
  exact (ht.scale _).mono (mul_le_mul_of_nonneg_right (root_bound hd hb hy) ht.pos)


end Corner.RayForm
