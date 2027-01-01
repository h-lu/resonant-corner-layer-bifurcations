module
public import Resonant.SeedSeries.Leading

@[expose] public noncomputable section
namespace Corner.SeedSeries
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {N n m k l i j : ℕ} {v : Normal} {R U : Family N} {a b c s r t h I : ℝ}
  {x y : E N} {f g u w χ : Line} {p q z : Field N} {O K : Set (E N)}
  {Y Z : E N → Line} {W : Coeff N}
open Shell ShellInvariant
variable {S T P : Field N → Prop} {J : Retraction v}
variable {F : ℕ → Line}

def mon (m : ℕ) (f : Line) : Line := fun s => s^m*f s
def slopeTerm (m : ℕ) (f : Line) (s : ℝ) := 2*(m:ℝ)*s^(m-1)*deriv f s
def valueTerm (m : ℕ) (f : Line) (s : ℝ) := (m:ℝ)*((m-1:ℕ):ℝ)*s^(m-2)*f s

lemma Admissible.coord : Admissible id := by
  refine ⟨contDiff_id,fun i => ?_⟩
  cases i with
  | zero => rw [iteratedDeriv_zero]; exact PolynomialGrowth.identity
  | succ i =>
    rw [iteratedDeriv_succ',show deriv (id : ℝ → ℝ) = fun _ => 1 from funext deriv_id]
    exact (Admissible.const 1).growth i

lemma Admissible.power (hf : Admissible f) (m : ℕ) : Admissible (f^m) := by
  induction m with
  | zero => rw [pow_zero]; exact .const 1
  | succ m ih => rw [pow_succ]; exact ih.mul hf

lemma Admissible.mon (hf : Admissible f) (m : ℕ) : Admissible (SeedSeries.mon m f) :=
  (Admissible.coord.power m).mul hf

lemma mon_deriv (hf : Admissible f) (m : ℕ) :
    deriv (mon m f) = fun s => (m:ℝ)*s^(m-1)*f s+s^m*deriv f s := by
  ext s
  have hd : DifferentiableAt ℝ (fun x : ℝ => x^m) s := differentiableAt_fun_id.pow m
  exact ((hd.hasDerivAt.mul (hf.reg.differentiable (by simp) s).hasDerivAt).deriv).trans
    (by rw [deriv_pow_field])

lemma power_deriv (m : ℕ) (s : ℝ) :
    deriv (deriv (fun t : ℝ => t^m)) s = (m:ℝ)*((m-1:ℕ):ℝ)*s^(m-2) := by
  rw [show deriv (fun t : ℝ => t^m) = fun t => (m:ℝ)*t^(m-1) from
    funext fun _ => deriv_pow_field _,deriv_const_mul_field,deriv_pow_field,
    Nat.sub_sub,mul_assoc]

lemma mon_action (hf : Admissible f) (v : Normal) (m : ℕ) (s : ℝ) :
    A v.lower (mon m f) s =
      s^m * A v.lower f s - slopeTerm m f s - valueTerm m f s := by
  have hd := (Admissible.coord.power m)
  let p := fun t : ℝ => t^m
  have hp : Admissible p := hd
  have he : deriv (mon m f) = deriv p * f + p * deriv f :=
    funext fun t => deriv_mul (hp.reg.differentiable (by simp) t)
      (hf.reg.differentiable (by simp) t)
  have hp' := hp.reg.differentiable (by simp)
  have hf' := hf.reg.differentiable (by simp)
  have h₁ := hp.der.reg.differentiable (by simp)
  have h₂ := hf.der.reg.differentiable (by simp)
  rw [A,A,iteratedDeriv_succ,iteratedDeriv_one,he,iteratedDeriv_succ,iteratedDeriv_one,
    deriv_add ((h₁.mul hf') s) ((hp'.mul h₂) s),deriv_mul (h₁ s) (hf' s),
    deriv_mul (hp' s) (h₂ s)]
  unfold p
  rw [power_deriv,deriv_pow_field,slopeTerm,valueTerm,mon]
  ring

end Corner.SeedSeries
