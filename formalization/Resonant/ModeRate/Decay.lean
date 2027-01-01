module
public import Resonant.ModeSource.Outside

@[expose] public noncomputable section
namespace Corner.ModeRate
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

def Flat (R : Regime ι) (X : ι → ℝ) := ∀ d : ℤ, Budget R d X

lemma cost (h : Flat R X₁) : Rate R true X₁ := by
  intro K
  obtain ⟨n,hk⟩ := exists_nat_gt K
  obtain ⟨C,hC,hb⟩ := h (↑(10*n:ℕ))
  have ht := (R.rpow (sub_pos.mpr hk)).const_mul C
  rw [mul_zero] at ht
  filter_upwards [hb,R.pos,ht.eventually (ge_mem_nhds one_pos)] with i hi hp hh
  refine hi.2.trans ?_
  rw [zpow_natCast,pow_mul,SlowEnergy.root_power hp.le,← Real.rpow_natCast,
    show (n:ℝ) = ((n:ℝ)-K)+K by ring,Real.rpow_add hp,← mul_assoc]
  exact mul_le_of_le_one_left (by positivity) hh

lemma pair_cost (h : Flat R (fun i => ‖A₀ i‖)) : Cost R true A₀ := cost h

lemma Flat.mono (h : Flat R X₁) (hn : ∀ i, 0 ≤ X₂ i)
    (he : ∀ᶠ i in R.l, X₂ i ≤ X₁ i) : Flat R X₂ :=
  fun d => (h d).mono hn he

lemma Flat.add (h : Flat R X₁) (h' : Flat R X₂) :
    Flat R (fun i => X₁ i + X₂ i) := fun d => (h d).add (h' d)

lemma Flat.mul (h : Flat R X₁) (h' : Budget R d X₂) :
    Flat R (fun i => X₁ i * X₂ i) := fun j => (h (j-d)).mul' h'

lemma Flat.left (h : Flat R X₂) (h' : Budget R d X₁) :
    Flat R (fun i => X₁ i * X₂ i) := fun j => h'.mul' (h (j-d))

lemma Flat.scale (h : Flat R X₁) (hc : 0 ≤ c) :
    Flat R (fun i => c * X₁ i) := fun j => (h j).scale hc

lemma Flat.plus (h : Flat R (fun i => ‖A₀ i‖)) (g : Flat R (fun i => ‖A₁ i‖)) :
    Flat R (fun i => ‖A₀ i + A₁ i‖) :=
  fun j => SlowTrial.plus (h j) (g j)

lemma Flat.minus (h : Flat R (fun i => ‖A₀ i‖)) (g : Flat R (fun i => ‖A₁ i‖)) :
    Flat R (fun i => ‖A₀ i - A₁ i‖) :=
  fun j => SlowTrial.minus (h j) (g j)

lemma Flat.congr (h : Flat R X₁) (he : ∀ᶠ i in R.l, X₂ i = X₁ i) : Flat R X₂ :=
  fun j => (h j).congr he

lemma sqrt_period_pos : 0 < Real.sqrt period := Real.sqrt_pos.mpr Meridian.positive

lemma height_power (R : Regime ι) (k : ℕ) :
    Budget R (10*(k:ℤ)) (fun i => R.h i^k) := by
  have ht := Budget.pow R (10*k)
  rw [Nat.cast_mul,Nat.cast_ofNat] at ht
  refine ht.congr ?_
  filter_upwards [R.pos] with i hi
  rw [pow_mul,SlowEnergy.root_power hi.le]

lemma loss_budget (R : Regime ι) (M : Cylinder) :
    Budget R 9 (fun i => loss M (R.h i)) :=
  (Budget.pow R 9).scale (price_nn M)

lemma inverse_budget (R : Regime ι) (k : ℕ) :
    Budget R (-10*(k:ℤ)) (fun i => (R.h i^k)⁻¹) := by
  refine (Budget.power R _).congr ?_
  filter_upwards [R.pos] with i hi
  rw [neg_mul,zpow_neg,← show ((10*k:ℕ):ℤ) = 10*k by push_cast; rfl,
    zpow_natCast,pow_mul,SlowEnergy.root_power hi.le]

end Corner.ModeRate
