module
public import Resonant.RayForm.Residual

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
lemma shape_bound (hv : Calibrated v) (hd : Geometry d) (hy : y ∈ d.surface)
    (hc : Cutoff χ d.r₀ a) (hh : 0 < h) : Sized d (shape v d χ h y) 1 := by
  apply (base hv hd hy hh).dom (shape_cont hv hc.cut).continuousOn
  intro t _
  rw [shape_eq,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hc.bound t)

lemma slope_bound (hv : Calibrated v) (hd : Geometry d) (hy : y ∈ d.surface)
    (hc : Cutoff χ d.r₀ a) (hh : h ∈ Ioc (0:ℝ) 1) (hb : Scales d B)
    (hA : ∀ t, |deriv χ t| ≤ A) :
    Sized d (fun t => h * deriv (shape v d χ h y) t)
      (2*(A^2 * 1 + 1^2 * (B^2 * total (deriv v.φ)))) := by
  have h₁ : ContinuousOn (fun t => h * deriv χ t) (window d) :=
    (continuous_const.mul (hc.cut.2.1.continuous_deriv (by simp))).continuousOn
  have h₂ (t) (_ : t ∈ window d) : |h * deriv χ t| ≤ A := by
    rw [abs_mul,abs_of_pos hh.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hh.2).trans (hA _)
  have he := ((base hv hd hy hh.1).mul h₁ h₂).add
    ((slope hv hd hy hh.1 hb).mul hc.cut.2.1.continuous.continuousOn (fun _ _ => hc.bound _))
  convert he using 2
  rw [shape_diff hv hd hy hc.cut,Pi.add_apply,Pi.mul_apply,Pi.mul_apply]
  ring

lemma cut_twice (hc : Cut χ d.r₀) : ∃ A > 0, ∀ t, |deriv (deriv χ) t| ≤ A :=
  bounded ((contDiff_infty_iff_deriv.mp hc.2.1).2.continuous_deriv (by simp))
    (cut_compact hc).deriv.deriv

def cost (v : Normal) (B C M A L : ℝ) :=
  2*(total (fun t => modelLoss v B C M t * v.φ t) +
    2*(L^2*1+(2*A)^2*(B^2*total (deriv v.φ))))

lemma residual_bound (hv : Calibrated v) (hl : Label d D) (he : Expansion v d D U W)
    (hu : Virial.Control d U c C H h) (hj : Velocity.Jets d U W M h) (hb : Scales d B)
    (hy : y ∈ D) (hc : Cutoff χ d.r₀ a) (hA : ∀ t, |deriv χ t| ≤ A)
    (hL : ∀ t, |deriv (deriv χ) t| ≤ L) :
    Sized d (residual v d U χ h y) (cost v B C M A L) := by
  have hf := contDiff_infty_iff_deriv.mp hc.cut.2.1
  have h₁ : ContinuousOn (fun t => h * deriv (deriv χ) t) (window d) :=
    (continuous_const.mul (hf.2.continuous_deriv (by simp))).continuousOn
  have h₂ : ContinuousOn (fun t => 2 * deriv χ t) (window d) :=
    (continuous_const.mul hf.2.continuous).continuousOn
  rw [residual_eq hv hu.geom hl hy hc.cut hu.pos]
  refine (potential_bound hv hl he hu hj hb hy hc).sub
    (((base hv hu.geom (hl.1 hy) hu.pos).mul h₁ (K := L) ?_).add
      ((slope hv hu.geom (hl.1 hy) hu.pos hb).mul h₂ (K := 2*A) ?_))
  · intro t _
    rw [abs_mul,abs_of_pos hu.pos]
    exact (mul_le_of_le_one_left (abs_nonneg _) hu.small_h).trans (hL _)
  intro t _
  rw [abs_mul,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  exact mul_le_mul_of_nonneg_left (hA _) (by norm_num)


end Corner.RayForm
