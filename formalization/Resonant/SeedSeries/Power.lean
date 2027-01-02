module
public import Resonant.SeedSeries.Order

@[expose] public noncomputable section
namespace Corner.SeedSeries
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {N n m k l i j : ℕ} {v : Normal} {R U : Family N} {a b c s r t h I : ℝ}
  {x y : E N} {f g u w χ : Line} {p q z : Field N} {O K : Set (E N)}
  {Y Z F G : E N → Line} {W : Coeff N}
open Shell ShellInvariant
variable {S T P : Field N → Prop} {J : Retraction v}
open NormalODE
variable {ρ : Field N}

lemma term_succ (m : ℕ) (p : Field N) : term (m+1) p = rho * term m p := by
  rw [term,term,pow_succ',mul_assoc]

lemma mix_step (hx : x ≠ 0) (hp : ContDiffAt ℝ ∞ p x) :
    mix (rho*p) x = rho x * mix p x + 2*p x := by
  rw [mix,mix,radialD,radialD,
    RefBuild.grad_mul ((rho_smooth hx).differentiableAt (by simp)) (hp.differentiableAt (by simp)),
    inner_add_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,rho_unit hx,Pi.mul_apply]
  ring

lemma lap_step (hx : x ≠ 0) (hp : ContDiffAt ℝ ∞ p x) :
    Lap (rho*p) x = rho x * Lap p x + mix p x := by
  change Lap (fun y => rho y * p y) x = _
  rw [Harmonic.product_lap ((rho_smooth hx).of_le (by simp)) (hp.of_le (by simp)),
    rho_lap hx,← inner_gradient_left,real_inner_comm (gradient rho x) (gradient p x),
    mix,radialD]
  ring

lemma mix_formula (ho : Patch O) (hp : Smooth O p) (hx : x ∈ O) (m : ℕ) :
    mix (term (m+1) p) x = term (m+1) (mix p) x +
      2*((m+1:ℕ):ℝ)*term m p x := by
  induction m with
  | zero =>
    rw [term_succ,term_zero,mix_step (ho.ne hx) (hp _ hx),term_succ,term_zero,
      Pi.mul_apply,Nat.cast_one,mul_one]
  | succ m ih =>
    rw [term_succ (m+1),mix_step (ho.ne hx) (term_smooth ho hp (m+1) _ hx),
      ih,term_succ (m+1),term_succ m p,Pi.mul_apply,Pi.mul_apply]
    simp only [Nat.cast_succ]
    ring

lemma lap_formula (ho : Patch O) (hp : Smooth O p) (hx : x ∈ O) (m : ℕ) :
    Lap (term (m+2) p) x = term (m+2) (Lap p) x +
      ((m+2:ℕ):ℝ) * term (m+1) (mix p) x +
      ((m+2:ℕ):ℝ) * ((m+1:ℕ):ℝ) * term m p x := by
  induction m with
  | zero =>
    rw [term_succ 1,lap_step (ho.ne hx) (term_smooth ho hp 1 _ hx),
      mix_formula ho hp hx 0,term_succ 0 p,term_zero,lap_step (ho.ne hx) (hp _ hx)]
    simp only [term_val]
    ring
  | succ m ih =>
    rw [show m.succ+2 = (m+2)+1 by omega,term_succ (m+2),
      lap_step (ho.ne hx) (term_smooth ho hp (m+2) _ hx),ih,mix_formula ho hp hx (m+1)]
    simp only [term_val,pow_succ,Nat.cast_succ]
    ring

end Corner.SeedSeries
