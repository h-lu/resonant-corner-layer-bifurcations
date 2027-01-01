module
public import Resonant.GroundBand.Projection

@[expose] public noncomputable section
namespace Corner.GroundBand
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip Rayleigh Rungs
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ γ η d A D B : ℝ} {S : Scale} {i j : Axis} {l k m n N : ℕ}
  {q p : Meridian.Index} {σ : Bool} {u w y f g : graph S.A} {T U : Op S}
  {W : Submodule ℂ (graph S.A)} {P : Problem S}

def angularEnergy (M : Cylinder) (h : ℝ) (u : graph S.A) :=
  (h*M.ρ)^2 * ‖Meridian.X S.A u‖^2

lemma kinetic (M : Cylinder) (h : ℝ) (u : graph S.A) :
    HasSum (fun q : Meridian.Index => (h*M.ρ*(q.2:ℝ))^2 * amount S u q)
      (angularEnergy M h u) := by
  simp only [mul_pow (h*M.ρ)]
  simp only [mul_assoc,angularEnergy]
  exact (angular_sum S u).mul_left ((h*M.ρ)^2)

lemma bounded_kinetic (M : Cylinder) (h : ℝ) (u : graph S.A) :
    0 ≤ angularEnergy M h u ∧ angularEnergy M h u ≤ Rungs.weight M h u := by
  unfold angularEnergy
  rw [weight_eq]
  exact ⟨by positivity,by linarith [sq_nonneg ‖J S.A u‖,sq_nonneg ‖Meridian.Z S.A u‖,sq_nonneg ‖Meridian.B S.A u‖]⟩

lemma mass_weight (M : Cylinder) (h : ℝ) (u : graph S.A) :
    Rayleigh.mass u ≤ Rungs.weight M h u := by
  rw [weight_eq,Rayleigh.mass]
  exact le_trans (le_trans (le_add_of_nonneg_right (by positivity))
    (le_add_of_nonneg_right (by positivity))) (le_add_of_nonneg_right (by positivity))

lemma no_other (hf : f ∈ first S) (hq : q.1 ≠ 0) : ⟪vector S.L q,J S.A f⟫_ℂ = 0 := by
  induction hf using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨i,rfl⟩ := hu
    rw [J_mode,vector_inner,ite_eq_right (fun he => hq (congrArg Prod.fst he))]
  | zero => simp
  | add _ _ _ _ h₁ h₂ => rw [map_add,inner_add_right,h₁,h₂,add_zero]
  | smul a _ _ he => rw [map_smul,inner_smul_right,he,mul_zero]

lemma first_energy (G : Ground v S γ) (hf : f ∈ first S) (M : Cylinder) (h : ℝ) :
    energy (central S M h) f = -v.a * Rayleigh.mass f + angularEnergy M h f := by
  apply (series S M h f).unique
  apply (((mass_sum S f).mul_left (-v.a)).add (kinetic M h f)).congr
  intro I
  apply Finset.sum_congr rfl
  intro q _
  by_cases hq : q.1 = 0
  · simp only [symbol,hq,G.bottom,add_mul]
  simp [amount,no_other hf hq]

namespace Split
variable (H : Split S M h γ f w)
include H

lemma amount_add (q : Meridian.Index) :
    amount S (f+w) q = amount S f q + amount S w q := by
  rcases H.2.1 q with he|he <;> simp [amount,inner_add_right,he]

lemma mass_add : Rayleigh.mass (f+w) = Rayleigh.mass f + Rayleigh.mass w := by
  apply (mass_sum S _).unique
  rw [show amount S (f+w) = fun q => amount S f q + amount S w q from funext H.amount_add]
  exact (mass_sum S f).add (mass_sum S w)

lemma energy_add :
    energy (central S M h) (f+w) = energy (central S M h) f + energy (central S M h) w := by
  apply (series S M h _).unique
  simpa only [H.amount_add,mul_add] using (series S M h f).add (series S M h w)

lemma kinetic_add :
    angularEnergy M h (f+w) = angularEnergy M h f + angularEnergy M h w := by
  apply (kinetic M h _).unique
  simpa only [H.amount_add,mul_add] using (kinetic M h f).add (kinetic M h w)

lemma weight_add : Rungs.weight M h (f+w) = Rungs.weight M h f + Rungs.weight M h w := by
  rw [Rungs.weight,H.energy_add,H.mass_add,Rungs.weight,Rungs.weight]
  ring

end Split

end Corner.GroundBand
