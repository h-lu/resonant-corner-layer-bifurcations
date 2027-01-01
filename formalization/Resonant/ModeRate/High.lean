module
public import Resonant.ModeRate.Decay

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

structure Large (R : Regime ι) (N : ι → ℕ) : Prop where
  high : ∀ᶠ i in R.l, High (R.h i) (N i)
  norm : Budget R (-10) (fun i => (N i:ℝ))

lemma Large.pos (H : Large R N) : ∀ᶠ i in R.l, 0 < (N i:ℝ) :=
  (H.high.and R.pos).mono fun _ hi => (Real.rpow_pos_of_pos hi.2 _).trans_le hi.1

lemma Large.inv (H : Large R N) : Budget R 3 (fun i => (N i:ℝ)⁻¹) := by
  refine (Budget.pow R 3).mono (fun _ => by positivity) ?_
  filter_upwards [H.high,R.pos,R.scale] with i hi hp hs
  refine (one_div_le_one_div_of_le (Real.rpow_pos_of_pos hp _) hi).trans' (one_div _).symm.le
    |>.trans ?_
  rw [one_div,← Real.rpow_neg hp.le,SlowEnergy.root,← Real.rpow_mul_natCast hp.le]
  exact Real.rpow_le_rpow_of_exponent_ge hp hs.2 (by norm_num)

lemma Large.shifted (H : Large R N) (ha : 0 < a) (k : ℕ) :
    Budget R (3*(k:ℤ)) (fun i => ((a*(N i:ℝ))⁻¹)^k) := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero,mul_zero,pow_zero]
    exact Budget.const R zero_le_one
  | succ k ih =>
    have hh := H.inv.scale (inv_nonneg.mpr ha.le)
    refine (ih.mul' hh (d := 3*((k+1:ℕ):ℤ))).congr ?_
    filter_upwards with i
    rw [pow_succ,mul_inv]

lemma Large.cover (H : Large R N) {F : ι → Finset ℤ}
    (he : ∀ᶠ i in R.l, (F i).card ≤ 2*N i+1) :
    Budget R (-10) (fun i => ((F i).card:ℝ)) := by
  refine ((H.norm.scale (by norm_num : (0:ℝ) ≤ 2)).add
    ((Budget.const R zero_le_one).lower (by decide))).mono (fun _ => by positivity) ?_
  filter_upwards [he] with i hi
  exact_mod_cast hi

lemma large (hh : ∀ᶠ i in R.l, High (R.h i) (N i)) (hc : 0 < C)
    (he : ∀ᶠ i in R.l, R.h i * N i ≤ C) : Large R N := by
  refine ⟨hh,((inverse_budget R 1).scale hc.le).mono (fun _ => by positivity) ?_⟩
  filter_upwards [he,R.pos] with i hi hp
  rw [pow_one,← div_eq_mul_inv,le_div_iff₀' hp]
  exact hi

end Corner.ModeRate
