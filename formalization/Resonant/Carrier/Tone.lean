module
public import Resonant.Carrier.Offset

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


lemma factors (ha : ‖α‖ ≤ A) (hb : ‖β‖ ≤ B) : ‖α * β‖ ≤ A*B := by
  rw [norm_mul]
  exact mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha)

lemma Tone.mul (ha : Tone b A a₀) (hb : Tone c B a₁) :
    Tone (b+c) (4*A*B) (a₀*a₁) := by
  have hc := mul_nonneg ha.nonneg hb.nonneg
  refine ⟨ha.circ.mul hb.circ,fun x => ?_,fun x => ?_,fun x => ?_⟩
  · exact (factors (ha.amp x) (hb.amp x)).trans (by linarith)
  · rw [shift_mul ha.circ hb.circ,Pi.add_apply]
    exact (norm_add_le ..).trans ((add_le_add (factors (ha.slope x) (hb.amp x))
      (factors (ha.amp x) (hb.slope x))).trans (by linarith))
  rw [shift_mul ha.circ hb.circ,shift_add ((ha.circ.shifted _).mul hb.circ)
    (ha.circ.mul (hb.circ.shifted _)),shift_mul (ha.circ.shifted _) hb.circ,
    shift_mul ha.circ (hb.circ.shifted _)]
  simp only [Pi.add_apply,Pi.mul_apply]
  exact (norm_add_le ..).trans ((add_le_add
    ((norm_add_le ..).trans (add_le_add (factors (ha.second x) (hb.amp x))
      (factors (ha.slope x) (hb.slope x))))
    ((norm_add_le ..).trans (add_le_add (factors (ha.slope x) (hb.slope x))
      (factors (ha.amp x) (hb.second x))))).trans_eq (by ring))

lemma shift_zero (a : ℝ → ℂ) : shift 0 a = deriv a := by ext; simp [shift]

lemma constant_tone (s : ℂ) : Tone 0 ‖s‖ (fun _ => s) := by
  refine ⟨⟨contDiff_const,fun _ => rfl⟩,fun _ => le_rfl,fun x => ?_,fun x => ?_⟩ <;>
    simp [shift_zero]

lemma Circular.bound (ha : Circular a₀) : ∃ C > 0, ∀ x, ‖a₀ x‖ ≤ C := by
  obtain ⟨C,hC,hb⟩ := circle_bound ha.smooth ha.per 0
  exact ⟨C,hC,fun x => by simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero,Function.uncurry_apply_pair] using hb 0 x⟩

lemma Circular.tone (ha : Circular a₀) : ∃ C > 0, Tone 0 C a₀ := by
  obtain ⟨A,hA,ha₀⟩ := ha.bound
  obtain ⟨B,hB,ha₁⟩ := ha.first.bound
  obtain ⟨C,hC,ha₂⟩ := ha.first.first.bound
  refine ⟨A+B+C,by positivity,ha,fun x => ?_,fun x => ?_,fun x => ?_⟩ <;>
    (try simp only [shift_zero]) <;> linarith [ha₀ x,ha₁ x,ha₂ x]


end Corner.Carrier
