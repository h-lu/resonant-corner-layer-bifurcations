module
public import Resonant.ModePolar.Sum

@[expose] public noncomputable section
namespace Corner.ModePolar
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Rungs (symbol weight_nn weight_sum mass_sum)
open Rayleigh (energy)
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b c r s h C t D A B ε γ δ η ρ : ℝ} {i j n m k l : ℕ} {σ τ : Bool}
  {u w y x : graph S.A} {p q : Meridian.Index} {I K I₁ I₂ : Set Meridian.Index}
  {f g e : Wave} {α β : ℂ} {z : ℤ} {T : Op S}
open ModeCut
open ModePrimitive (shift Far Apart loss loss_nn)
open SlowEnergy (Thin price price_nn angle)
open SlowSup (Angular Controlled Estimates)
open CubicDecay (Bounded Slow)
open Away (Regime Cost Rate)
variable {f₁ g₁ f₂ g₂ : Wave} {ι : Type} {R : Regime ι} {U V W : ι → Wave}
  {N P : ι → ℕ} {Z₀ Z₁ : ι → ℤ} {X₁ X₂ X₃ : ι → ℝ} {d d₁ d₂ : ℤ}
  {Y Y₁ Y₂ : ι → graph S.A} {I₀ K₀ : ι → Set Meridian.Index}
open ModeSource (spin)
open SlowSup renaming Bound → Budget
open SlowEnergy renaming root → tenth
variable {A₀ A₁ : ι → ℂ} {F₀ F₁ : ι → graph S.A → ℂ}
open ModeRate
open Quartic (Gap)
variable {G : ι → Wave}
open ModeLocal
open ModeRate renaming Flat → Negligible

open ModeShell
variable {m₀ : ι → ℕ} {κ μ ξ : ℝ}
open ModeGap
open ModeSource (spin_zero spin_mul spin_star spin_rapid spin_norm spin_cast)
open SlowSource (rhs partner)
open SlowDemod (envelope)
open Carrier (forcingLine)
open ModeProduct (solve moment joint coeffB coeffC)
open Quartic (bracket_add bracket_mul bracket_conj inverse_symm)
variable {f₃ g₃ : Wave} {α₁ α₂ α₃ : ℂ} {p₁ p₂ p₃ : ℝ}

def cap (α β : ℂ) := (‖α‖+‖β‖)^2
def sumSq (α β : ℂ) := ‖α‖^2 + ‖β‖^2

lemma sumSq_nn (α β : ℂ) : 0 ≤ sumSq α β :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

lemma sumSq_eq (α β : ℂ) :
    (sumSq α β:ℂ) = α * conj α + β * conj β := by
  rw [sumSq,Complex.ofReal_add,Complex.mul_conj,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq]

lemma realK (M : Cylinder) (h : ℝ) (f : Wave) :
    star (sourceK M h f) = sourceK M h f := by
  funext z x
  simp only [sourceK,Pi.star_apply,star_mul,Complex.star_def,Complex.conj_ofReal,
    starRingEnd_self_apply]
  ring

lemma squareK (M : Cylinder) (h : ℝ) (f : Wave) (α β : ℂ) :
    sourceK M h (twoWave f α β) = three (sourceK M h f) (sourceW M h f)
      (sumSq α β) (α*β) (conj (α*β)) := by
  funext z x
  simp only [sourceK,twoWave,three,sourceW,Pi.smul_apply,Pi.add_apply,Pi.star_apply,smul_eq_mul,
    sumSq_eq,Complex.star_def,map_add,map_mul,map_pow,Complex.conj_ofReal,starRingEnd_self_apply]
  ring

lemma squareW (M : Cylinder) (h : ℝ) (f : Wave) (α β : ℂ) :
    sourceW M h (twoWave f α β) = three (sourceK M h f) (sourceW M h f)
      (2*α*conj β) (α^2) ((conj β)^2) := by
  funext z x
  simp only [sourceK,twoWave,three,sourceW,Pi.smul_apply,Pi.add_apply,Pi.star_apply,smul_eq_mul,
    Complex.star_def,map_mul,map_pow,Complex.conj_ofReal]
  ring

lemma sizesK (α β : ℂ) :
    ‖(sumSq α β:ℂ)‖ ≤ cap α β ∧ ‖α*β‖ ≤ cap α β ∧ ‖conj (α*β)‖ ≤ cap α β := by
  rw [Complex.norm_real,Real.norm_of_nonneg (sumSq_nn ..),Complex.norm_conj,norm_mul]
  unfold sumSq cap
  have ht := mul_nonneg (norm_nonneg α) (norm_nonneg β)
  constructor
  · linarith
  constructor <;> linarith [sq_nonneg ‖α‖,sq_nonneg ‖β‖]

lemma sizesW (α β : ℂ) :
    ‖2*α*conj β‖ ≤ cap α β ∧ ‖α^2‖ ≤ cap α β ∧ ‖(conj β)^2‖ ≤ cap α β := by
  simp only [norm_mul,Complex.norm_conj,norm_pow,show ‖(2:ℂ)‖ = 2 by norm_num,cap]
  have ht := mul_nonneg (norm_nonneg α) (norm_nonneg β)
  refine ⟨?_,?_,?_⟩ <;> linarith [sq_nonneg ‖α‖,sq_nonneg ‖β‖]

lemma combine (p q u w : ℝ) (α β : ℂ) :
    -4 * main p q (sumSq α β) (α*β) (conj (α*β)) -
    2 * main u w (2*α*conj β) (α^2) ((conj β)^2) =
      quartic (-4*p-2*w) (-4*(p+q+u)) α β := by
  rw [main,main,Complex.norm_real,Real.norm_of_nonneg (sumSq_nn ..)]
  simp only [sumSq,quartic,norm_mul,norm_pow,Complex.norm_conj,show ‖(2:ℂ)‖ = 2 by norm_num]
  ring

end Corner.ModePolar
