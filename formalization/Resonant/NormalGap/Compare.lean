module
public import Resonant.NormalGap.Charge

@[expose] public noncomputable section
namespace Corner.NormalGap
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
lemma square_bound {x y : ℝ} (hε : 0 ≤ ε) (ha : |a| ≤ x) (hb : |b| ≤ ε*y) :
    (a+b)^2 ≤ (1+ε)*x^2 + (ε+ε^2)*y^2 := by
  have he := (abs_add_le a b).trans (add_le_add ha hb)
  refine (sq_abs _).symm.trans_le ((pow_le_pow_left₀ (abs_nonneg _) he 2).trans ?_)
  linarith only [mul_nonneg hε (sq_nonneg (x-y))]

lemma kinetic (hd : Geometry d) (hy : y ∈ d.surface) (hp : Ready v d D U χ γ ε h k)
    (hε : 0 ≤ ε) (hh : 0 < h) (hf : Local d f) (hr : r ∈ window d) :
    h^2 * deriv (test d y k f) r ^ 2 ≤ jac d y r *
      ((1+ε) * (h^2 * deriv f r ^ 2) + (ε+ε^2)*f r ^ 2) := by
  let H := halfJac d y r
  let F := localized d y k
  have hH : 0 < H := half_pos hd hy hr
  have h₁ : |h * (F r * deriv f r)| ≤ H*|h * deriv f r| := by
    change |h * (k r * H * deriv f r)| ≤ _
    rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_pos hH]
    calc
      _ ≤ |h| * (1*H * |deriv f r|) := by gcongr; exact hp.cap r
      _ = _ := by ring
  have h₂ : |h * (deriv F r * f r)| ≤ ε * (H*|f r|) := by
    rw [← mul_assoc,abs_mul,abs_mul,abs_of_pos hh,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hp.slow _ hy _ hr) (abs_nonneg _)
  have he := square_bound hε h₁ h₂
  rw [← mul_add,add_comm (F r * _)] at he
  have hF : DifferentiableAt ℝ F r := (localized_reg hd hy hp.cut hr).differentiableAt one_ne_zero
  have hq : deriv (test d y k f) r = deriv F r * f r + F r * deriv f r :=
    deriv_fun_mul hF ((hf _ hr).differentiableAt one_ne_zero)
  rw [hq,← mul_pow,← half_sq hd hy hr]
  refine he.trans_eq ?_
  simp only [H,mul_pow,sq_abs]
  ring

lemma scalar_potential {z x : ℝ} (he : 0 ≤ ε) (hx : |x| ≤ 1)
    (hc : z < γ → x = 1) (hm : x ≠ 0 → |z - a| ≤ ε) :
    (a-γ)*x^2 ≤ z-γ+ε := by
  have hl : x^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hx 2
  rcases lt_or_ge z γ with hz|hz
  · rw [hc hz,one_pow,mul_one]
    linarith only [(abs_le.mp (hm (by rw [hc hz]; exact one_ne_zero))).1]
  by_cases hn : x = 0
  · rw [hn]; nlinarith
  have hi : a-γ ≤ z-γ+ε := by linarith only [(abs_le.mp (hm hn)).1]
  exact (mul_le_mul_of_nonneg_right hi (sq_nonneg _)).trans
    (mul_le_of_le_one_right (by linarith) hl)

lemma potential (hd : Geometry d) (hy : y ∈ d.surface) (hp : Ready v d D U χ γ ε h k)
    (hε : 0 ≤ ε) (hr : r ∈ window d) (f : Line) :
    (2*W₀ v d D y (r/h) - γ)*test d y k f r ^ 2 ≤
      jac d y r * ((Z d U h (d.atR y r)-γ+ε)*f r ^ 2) := by
  have he := scalar_potential hε (hp.cap r) (hp.high _ hy _ hr) (hp.model _ hy _ hr)
  rw [test,localized,mul_pow,mul_pow,half_sq hd hy hr]
  convert mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he (sq_nonneg (f r)))
    (jac_pos hd hy hr).le using 1
  ring


end Corner.NormalGap
