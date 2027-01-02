module
public import Resonant.Carrier.Cross

@[expose] public noncomputable section
namespace Corner.Carrier
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Meridian
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g w : Wave} {a b x y h c r t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
variable {S : Scale} {P : Strip.Bound S M h} {u : Wave} {l k : ℕ}
open Centers Quartic
variable {σ τ : Bool}
variable {p q : ℝ} {s : ℂ}
variable {e d ξ ζ : Wave} {α β γ μ : ℂ}
variable {R : ℝ} {z : ℝ}
open Asymptotics Trial FlatForm
variable {F G Y U V : Line} {a₀ a₁ a₂ a₃ : ℝ → ℂ}


lemma expanded (ha : Circular a₀) (b : ℝ) (x : ℝ) :
    deriv (deriv a₀) x = shift b (shift b a₀) x +
      (2*Complex.I*b)*shift b a₀ x - (b:ℂ)^2*a₀ x := by
  have he : deriv (shift b a₀) x =
      deriv (deriv a₀) x - Complex.I*b*deriv a₀ x :=
    ((ha.first.diff x).hasDerivAt.sub ((ha.diff x).hasDerivAt.const_mul _)).deriv
  have ht := Complex.I_sq
  unfold shift at he ⊢
  rw [he]
  linear_combination ((b:ℂ)^2 * a₀ x) * ht

lemma Tone.derivative_bound (ha : Tone b A a₀) (x : ℝ) :
    ‖deriv a₀ x‖ ≤ A + |b| * A := by
  have hh := norm_add_le (shift b a₀ x) (Complex.I*b*a₀ x)
  rw [show shift b a₀ x + Complex.I*b*a₀ x = deriv a₀ x from sub_add_cancel _ _] at hh
  refine hh.trans (add_le_add (ha.slope x) (factors ?_ (ha.amp x)))
  rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]

lemma Tone.second_bound (ha : Tone b A a₀) (x : ℝ) :
    ‖deriv (deriv a₀) x + (b:ℂ)^2*a₀ x‖ ≤ A + 2*|b| * A := by
  rw [expanded ha.circ b,sub_add_cancel]
  refine (norm_add_le ..).trans (add_le_add (ha.second x) (factors ?_ (ha.slope x)))
  rw [norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  simp

lemma Tone.grad (ha : Tone b A a₀) (hh : 0 ≤ h) (hh' : h ≤ 1)
    (hb : h*|b| ≤ B) (x : ℝ) : h*‖deriv a₀ x‖ ≤ (1+B)*A := by
  refine (mul_le_mul_of_nonneg_left (ha.derivative_bound x) hh).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hh' ha.nonneg,mul_le_mul_of_nonneg_right hb ha.nonneg]

lemma Tone.err (ha : Tone b A a₀) (hh : 0 ≤ h) (hh' : h ≤ 1)
    (hb : h*|b| ≤ B) (he : |(h*M.ρ*b)^2 - t*v.a| ≤ C*h) (x : ℝ) :
    ‖angularError v M h t a₀ x‖ ≤ (C+M.ρ^2*(1+2*B))*A*h := by
  have heq : angularError v M h t a₀ x =
      (((h*M.ρ*b)^2 - t*v.a:ℝ):ℂ)*a₀ x -
      (((h*M.ρ)^2:ℝ):ℂ) * (deriv (deriv a₀) x + (b:ℂ)^2*a₀ x) := by
    unfold angularError
    push_cast
    ring
  rw [heq]
  have hp : ‖(((h*M.ρ*b)^2 - t*v.a:ℝ):ℂ)‖ ≤ C*h := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact he
  have hρ : ‖(((h*M.ρ)^2:ℝ):ℂ)‖ ≤ (h*M.ρ)^2 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  refine (norm_sub_le ..).trans ((add_le_add (factors hp (ha.amp x))
    (factors hρ (ha.second_bound x))).trans ?_)
  have ht := mul_nonneg (mul_nonneg hh (sq_nonneg M.ρ)) ha.nonneg
  linarith only [mul_le_mul_of_nonneg_left hh' ht,mul_le_mul_of_nonneg_left hb ht]


end Corner.Carrier
