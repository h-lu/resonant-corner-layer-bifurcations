module
public import Resonant.Carrier.Equation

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


def shift (b : ℝ) (a : ℝ → ℂ) (x : ℝ) := deriv a x - Complex.I*b*a x

structure Tone (b A : ℝ) (a : ℝ → ℂ) : Prop where
  circ : Circular a
  amp : ∀ x, ‖a x‖ ≤ A
  slope : ∀ x, ‖shift b a x‖ ≤ A
  second : ∀ x, ‖shift b (shift b a) x‖ ≤ A

lemma Circular.sub (ha : Circular a₀) (hb : Circular a₁) : Circular (a₀-a₁) :=
  ⟨ha.smooth.sub hb.smooth,ha.per.sub hb.per⟩

lemma Circular.shifted (ha : Circular a₀) (b : ℝ) : Circular (shift b a₀) :=
  ha.first.sub (ha.scale _)

lemma shift_add (ha : Circular a₀) (hb : Circular a₁) (b : ℝ) :
    shift b (a₀+a₁) = shift b a₀ + shift b a₁ := by
  funext x
  simp only [shift,deriv_add (ha.diff x) (hb.diff x),Pi.add_apply]
  ring

lemma shift_mul (ha : Circular a₀) (hb : Circular a₁) (b c : ℝ) :
    shift (b+c) (a₀*a₁) = shift b a₀ * a₁ + a₀ * shift c a₁ := by
  funext x
  simp only [shift,deriv_mul (ha.diff x) (hb.diff x),Pi.add_apply,Pi.mul_apply,Complex.ofReal_add]
  ring

lemma shift_star (ha : Circular a₀) (b : ℝ) : shift (-b) (star a₀) = star (shift b a₀) := by
  funext x
  have he : deriv (star a₀) x = star (deriv a₀ x) := ((ha.diff x).hasDerivAt.star).deriv
  simp only [shift,he,Pi.star_apply,star_sub,star_mul,Complex.star_def,Complex.conj_ofReal,
    Complex.conj_I,Complex.ofReal_neg]
  ring

lemma Tone.star (ha : Tone b A a₀) : Tone (-b) A (star a₀) := by
  refine ⟨ha.circ.conj,fun x => ?_,fun x => ?_,fun x => ?_⟩
  · simpa using ha.amp x
  · rw [shift_star ha.circ,Pi.star_apply,norm_star]
    exact ha.slope x
  · rw [shift_star ha.circ,shift_star (ha.circ.shifted _),Pi.star_apply,norm_star]
    exact ha.second x

lemma Tone.nonneg (ha : Tone b A a₀) : 0 ≤ A := (norm_nonneg _).trans (ha.amp 0)

lemma Tone.mono (ha : Tone b A a₀) (h : A ≤ B) : Tone b B a₀ :=
  ⟨ha.circ,fun x => (ha.amp x).trans h,fun x => (ha.slope x).trans h,fun x => (ha.second x).trans h⟩


end Corner.Carrier
