module
public import Resonant.Carrier.Tone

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


lemma average_norm (hb : ∀ x, ‖a₀ x‖ ≤ B) : ‖average a₀‖ ≤ B := by
  rw [average,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Meridian.positive,
    div_le_iff₀ Meridian.positive]
  have ht := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := period) (f := a₀) (fun x _ => hb x)
  simpa [abs_of_pos Meridian.positive,mul_comm] using ht

lemma Circular.shift_average (ha : Circular a₀) (b : ℝ) :
    average (shift b a₀) = -(Complex.I*b) * average a₀ := by
  have hd := ha.first.smooth.continuous.intervalIntegrable (μ := volume) 0 period
  have he := intervalIntegral.integral_deriv_eq_sub (fun x _ => ha.diff x) hd
  have ht : a₀ period = a₀ 0 := by simpa using ha.per 0
  unfold average shift
  rw [intervalIntegral.integral_sub hd ((ha.scale _).smooth.continuous.intervalIntegrable _ _),
    he,ht,sub_self,intervalIntegral.integral_const_mul]
  ring

lemma Tone.average_bound (ha : Tone b A a₀) :
    |b| * ‖average a₀‖ ≤ A := by
  have ht := average_norm ha.slope
  rw [ha.circ.shift_average,norm_mul,norm_neg,norm_mul,Complex.norm_I,one_mul,
    Complex.norm_real,Real.norm_eq_abs] at ht
  exact ht

lemma cross (ha : Tone b A a₀) (hb : Tone c B a₁) :
    |c-b| * ‖pair a₀ a₁‖ ≤ 4*A*B := by
  rw [sub_eq_add_neg,add_comm]
  exact (ha.star.mul hb).average_bound

lemma different (ha : Tone b A a₀) (hb : Tone c B a₁) (hε : 0 ≤ ε)
    (hc : 1 ≤ ε*|c-b|) : ‖pair a₀ a₁‖ ≤ 4*A*B*ε := by
  have ht := mul_le_mul_of_nonneg_right hc (norm_nonneg (pair a₀ a₁))
  rw [one_mul,mul_assoc] at ht
  exact ht.trans ((mul_le_mul_of_nonneg_left (cross ha hb) hε).trans_eq (mul_comm ..))

lemma self (hh : ∀ x, ‖a₀ x‖^2 = F x) : pair a₀ a₀ = (avg F:ℂ) := by
  have he (x : ℝ) : star (a₀ x)*a₀ x = (F x:ℂ) := by
    rw [← hh]
    exact Strip.sesq_diag _
  simp only [pair,average,avg,he,intervalIntegral.integral_ofReal,Complex.ofReal_div]


end Corner.Carrier
