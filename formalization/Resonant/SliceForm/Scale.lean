module
public import Resonant.SliceForm.Split

@[expose] public noncomputable section
namespace Corner.SliceForm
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
open RayForm
variable {z e ξ ζ : E N} {p m b₀ : Field N} {F G : E N → Line}

open Decay

def generator (v : Normal) : Line := fun t => (1/2:ℝ)*v.φ t + t * deriv v.φ t

lemma generator_cont (hv : Calibrated v) : Continuous (generator v) :=
  (continuous_const.mul hv.smooth.continuous).add
    (continuous_id.mul (hv.smooth.continuous_deriv (by simp)))

lemma generator_exp (hv : Calibrated v) : Exponential (generator v) :=
  (hv.tail.value.swap (PolynomialGrowth.const (1/2))).add (hv.tail.slope.swap PolynomialGrowth.identity)

lemma param_diff (hv : Calibrated v) (hq : 0 < q) (hh : 0 < h) (c r : ℝ) :
    HasDerivAt (fun t => c * Corner.Dilation.scale (t / h) v.φ r)
      (c * Corner.Dilation.scale (q / h) (generator v) r / q) q := by
  have hp := div_pos hq hh
  have h₁ := (hasDerivAt_id' q).div_const h
  have h₂ := (hv.smooth.differentiable (by simp) (q / h * r)).hasDerivAt.comp q (h₁.mul_const r)
  have he := ((h₁.sqrt hp.ne').mul h₂).const_mul c
  convert he using 1
  · rfl
  unfold Corner.Dilation.scale generator
  simp only [Function.comp_apply]
  have hs := (Real.sqrt_pos.mpr hp).ne'
  field_simp
  rw [Real.sq_sqrt hp.le]
  field_simp

lemma shape_tang (hv : Calibrated v) (hd : Geometry d) (hy : y ∈ d.surface)
    (hc : Cut χ d.r₀) (hh : 0 < h) (hr : r ∈ window d) :
    tang d y (fun z => shape v d χ h z r) =
      (χ r * Corner.Dilation.scale (Zoom.root d y / h) (generator v) r / Zoom.root d y) •
        tang d y (Zoom.root d) := by
  have hq := (Zoom.kappa_around hd hy).self_of_nhds.2.differentiableAt (by simp)
  have hf := (param_diff hv (root_pos hd hy) hh (χ r) r).comp_hasFDerivAt y hq.hasFDerivAt
  have he := tang_congr hd hy ((along_shape hv hd hy hc h).diff hr) hf.differentiableAt
    (Eventually.of_forall fun z hz => by rw [shape_eq,bare_eq hd hz]; rfl)
  apply ext_inner_right ℝ
  intro e
  rw [he,real_inner_smul_left,tang_inner,tang_inner,hf.fderiv]
  simp

lemma rate (hd : Geometry d) : ∃ B > 0, ∀ y ∈ d.surface,
    ‖tang d y (Zoom.root d)‖ / Zoom.root d y ≤ B := by
  obtain ⟨B,hb,hu⟩ := RefBuild.compact_upper hd.surface_compact
    (p := fun y => ‖fderiv ℝ (Zoom.root d) y‖ / Zoom.root d y) (fun y hy => by
      have hf := (Zoom.kappa_around hd hy).self_of_nhds.2
      exact ((hf.continuousAt_fderiv (by simp)).norm.div hf.continuousAt
        (root_pos hd hy).ne').continuousWithinAt)
  refine ⟨B,hb,fun y hy => le_trans ?_ (hu y hy)⟩
  exact div_le_div_of_nonneg_right ((contract hd hy _).trans_eq
    (by rw [TauCeti.norm_gradient_eq_norm_fderiv])) (root_pos hd hy).le



lemma shape_cost (hv : Calibrated v) (hd : Geometry d) (hy : y ∈ d.surface)
    (hc : Cutoff χ d.r₀ a) (hh : 0 < h) (hb : 0 < B)
    (hu : ‖tang d y (Zoom.root d)‖ / Zoom.root d y ≤ B) :
    Sized d (fun r => ‖tang d y (fun z => shape v d χ h z r)‖) (B^2 * total (generator v)) := by
  have hq := root_pos hd hy
  have ht := dilation (d := d) (generator_cont hv) (generator_exp hv) (div_pos hq hh)
  apply (ht.scale B).dom (along_shape hv hd hy hc.cut h).cont.norm
  intro r hr
  rw [abs_norm,shape_tang hv hd hy hc.cut hh hr,norm_smul,Real.norm_eq_abs,abs_div,abs_mul,
    abs_of_pos hq,abs_mul,abs_of_pos hb]
  let s := |Corner.Dilation.scale (Zoom.root d y / h) (generator v) r|
  calc
    _ = |χ r| * (‖tang d y (Zoom.root d)‖ / Zoom.root d y * s) := by dsimp [s]; ring
    _ ≤ 1 * (B * s) := mul_le_mul (hc.bound r)
      (mul_le_mul_of_nonneg_right hu (abs_nonneg _)) (by dsimp [s]; positivity) zero_le_one
    _ = _ := one_mul _


end Corner.SliceForm
