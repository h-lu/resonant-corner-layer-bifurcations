module
public import Resonant.Drift.Result

@[expose] public noncomputable section
namespace Corner.Fast
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce RankOne Directional Control
variable {N : ℕ} {d : Data N} {D K : Set (E N)} {v : Normal} {U V V₀ : Family N}
  {x y z : E N} {ψ f g φ : Field N} {χ η w : Line} {a b c r s t h C ε : ℝ}
  {H l : ℕ → ℝ} {Ψ : ℕ → Field N} {L γ ρ d₀ J₂ : ℝ}
  {p : Pulses N} {i k n j : ℕ} {m : ℤ}
  {W Y B₀ : Coeff N} {F G Z₀ : E N → Line} 
  {A₀ W₀ : Past N} {Y₀ : Set (Field N)} {p₀ T₀ pwr : ℝ}
  {Ξ : ℕ → Controls → ScalarChart N} {u : Field N} {r₀ r₁ : Controls}
  {B : Base N} {u₀ v₀ w₀ a₀ b₀ z₀ : X B} {Φ : RealChart N}
  {T : Outside.Collar B.d} {M : Annulus.Frame B.d D ρ}
open Isolate Corner.Complement
variable {Z₁ V₁ : ℝ → X B} {μ : Line} {f₀ g₀ : X B}
open Zoom
variable {δ : ℝ}

def radius (N : ℕ) := 1/(2*(2+4*(2*(N:ℝ)+1)))

lemma radius_pos (N : ℕ) : 0 < radius N := by unfold radius; positivity
lemma radius_le (N : ℕ) : radius N ≤ 1 := by
  rw [radius,div_le_iff₀ (by positivity)]
  linarith [(Nat.cast_nonneg (α := ℝ) N)]

lemma center (hc : 0 < C)
    (hf : ∀ x ∈ closedBall (0 : E N) 1, ContDiffAt ℝ 2 f x ∧
      |f x| ≤ C ∧ |Lap f x| ≤ C)
    (hy : ‖y‖ ≤ radius N) :
    |f 0|-C/2 ≤ |f y| := by
  have ht := hy.trans (radius_le N)
  have h₀ : (0:E N) ∈ closedBall 0 1 := by simp
  have hy' := mem_closedBall_zero_iff.mpr ht
  have ha := two_point hc hf h₀ hy'
  have hb := two_point hc hf hy' h₀
  simp only [norm_zero,dist_zero_left,dist_zero_right] at ha hb
  have hk : 2*C*‖y‖^2+(2*(N:ℝ)+1)*C*parabola ‖y‖ ≤ C/2 := by
    have h₁ : ‖y‖^2 ≤ ‖y‖ := by nlinarith [norm_nonneg y]
    have h₂ : parabola ‖y‖ ≤ 4*‖y‖ := sub_le_self _ (sq_nonneg _)
    refine (add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity))
      (mul_le_mul_of_nonneg_left h₂ (by positivity))).trans ?_
    rw [radius,le_div_iff₀ (by positivity)] at hy
    linarith only [mul_le_mul_of_nonneg_left hy hc.le]
  have hi : |f 0-f y| ≤ C/2 := abs_le.mpr ⟨by linarith,by linarith⟩
  linarith [abs_sub_abs_le_abs_sub (f 0) (f y)]

lemma spread (hc : 0 < C) (hr : 0 < r)
    (hf : ∀ z ∈ closedBall x r, ContDiffAt ℝ 2 f z ∧
      |f z| ≤ C ∧ r^2 * |Lap f z| ≤ C)
    (hy : y ∈ ball x (radius N*r)) : |f x|-C/2 ≤ |f y| := by
  let z := r⁻¹ • (y-x)
  have hz : ‖z‖ ≤ radius N := by
    rw [show z = r⁻¹ • (y-x) from rfl,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr),inv_mul_le_iff₀ hr,← dist_eq_norm,mul_comm]
    exact (mem_ball.mp hy).le
  have h₁ : ∀ w ∈ closedBall (0:E N) 1, ContDiffAt ℝ 2 (zoom x r f) w ∧
      |zoom x r f w| ≤ C ∧ |Lap (zoom x r f) w| ≤ C := by
    intro w hw
    have he : x+r • w ∈ closedBall x r := by
      rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
      exact mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.mp hw)
    have h := hf _ he
    rw [lap_zoom _ _ _ _ h.1,abs_mul,abs_of_nonneg (sq_nonneg r)]
    exact ⟨h.1.comp (f := fun z => x+r • z) _ (by fun_prop),h.2⟩
  simpa only [zoom,z,smul_zero,add_zero,smul_inv_smul₀ hr.ne',add_sub_cancel] using center hc h₁ hz


end Corner.Fast
