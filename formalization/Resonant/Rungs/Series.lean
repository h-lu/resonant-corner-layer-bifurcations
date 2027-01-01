module
public import Resonant.Rungs.Angular

@[expose] public noncomputable section
namespace Corner.Rungs
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {P Q : Problem S} {R : Resolution P} {D : Resolution Q}
  {u w y : graph S.A} {A B T : Op S} {k i j n m : ℕ}
  {a b c h s t C K r δ ρ ε : ℝ} {M : Cylinder} {v : Normal} {L : Levels}
open Strip Rayleigh
variable {q p : Meridian.Index} {l : ℤ} {σ : Bool} {f g : Wave}
  {δ₀ γ η d z x : ℝ} {W : Submodule ℂ (graph S.A)}


def symbol (S : Scale) (M : Cylinder) (h : ℝ) (q : Meridian.Index) :=
  S.L.lam q.1 + (h*M.ρ*(q.2:ℝ))^2

lemma mass_sum (S : Scale) (u : graph S.A) :
    HasSum (amount S u) (Rayleigh.mass u) := parseval S.L (J S.A u)

lemma series (S : Scale) (M : Cylinder) (h : ℝ) (u : graph S.A) :
    HasSum (fun q => symbol S M h q * amount S u q) (energy (central S M h) u) := by
  rw [central_eq]
  apply (((energy_sum S u).add ((angular_sum S u).mul_left ((h*M.ρ)^2-1))).sub
    ((mass_sum S u).mul_left S.d)).congr
  intro P
  apply Finset.sum_congr rfl
  intro q _
  dsimp only [symbol,level,amount]
  ring

lemma lower_bound (M : Cylinder) (h : ℝ) (u : graph S.A)
    (ho : ∀ q, symbol S M h q < a → ⟪vector S.L q,J S.A u⟫_ℂ = 0) :
    a * Rayleigh.mass u ≤ energy (central S M h) u := by
  apply hasSum_le _ ((mass_sum S u).mul_left a) (series S M h u)
  intro q
  by_cases ht : symbol S M h q < a
  · simp [amount,ho q ht]
  exact mul_le_mul_of_nonneg_right (not_lt.mp ht) (amount_nonneg _ _)

lemma upper_bound (M : Cylinder) (h : ℝ) (u : graph S.A)
    (ho : ∀ q, a < symbol S M h q → ⟪vector S.L q,J S.A u⟫_ℂ = 0) :
    energy (central S M h) u ≤ a * Rayleigh.mass u := by
  apply hasSum_le _ (series S M h u) ((mass_sum S u).mul_left a)
  intro q
  by_cases ht : a < symbol S M h q
  · simp [amount,ho q ht]
  exact mul_le_mul_of_nonneg_right (not_lt.mp ht) (amount_nonneg _ _)


end Corner.Rungs
