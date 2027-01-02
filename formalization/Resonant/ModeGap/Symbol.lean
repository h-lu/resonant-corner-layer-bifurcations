module
public import Resonant.ModeShell.Interior

@[expose] public noncomputable section
namespace Corner.ModeGap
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

def twice (N : ι → ℕ) : ι → ℤ := fun i => 2*(N i:ℤ)
def doubled (P : ι → ℕ) := fun i => 2*P i
def energyAt (M : Cylinder) (h : ℝ) (m : ℕ) (z : ℤ) :=
  (h*M.ρ*(z:ℝ))^2 + (h*m)^2

lemma full (E : Estimates v S M)
    (hs : 0 < δ) (hg : ∀ᶠ i in R.l, ∀ q ∈ I₀ i,
      δ ≤ |energyAt M (R.h i) (P i) q.2 - v.a|) :
    Clear R S M P I₀ := by
  obtain ⟨γ,hγ⟩ := E.ground
  refine ⟨min δ γ,lt_min hs hγ.pos,?_⟩
  filter_upwards [hg] with i hi q hq
  unfold value symbol
  by_cases h : q.1 = 0
  · rw [h,hγ.bottom,show ∀ x y, -v.a+x+y = x+y-v.a from fun _ _ => by ring]
    exact (min_le_left ..).trans (hi _ hq)
  refine (min_le_right ..).trans ((hγ.gap _ h).trans (le_trans ?_ (le_abs_self _)))
  exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) (le_add_of_nonneg_right (sq_nonneg _))

lemma energy_diff (M : Cylinder) (h : ℝ) (m : ℕ) (p z : ℤ) :
    |energyAt M h m p - energyAt M h m z| =
      (h*M.ρ)^2 * |(p:ℝ)-z| * |(p:ℝ)+z| := by
  have he : energyAt M h m p - energyAt M h m z =
      (h*M.ρ)^2 * ((p:ℝ)-z) * ((p:ℝ)+z) := by unfold energyAt; ring
  rw [he,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg _)]

lemma energy_le (hz : |(z:ℝ)| ≤ 2*n) (hr : r ≤ 1) (hq : q ∈ disk z n r)
    (M : Cylinder) (h : ℝ) (m : ℕ) :
    |energyAt M h m q.2 - energyAt M h m z| ≤ 5*r*(meridianK M h n)^2 := by
  change |(q.2:ℝ)-z| ≤ r*n at hq
  have hs : |(q.2:ℝ)+z| ≤ 5*n := by
    have ha := abs_add_le ((q.2:ℝ)-z) ((z:ℝ)+z)
    rw [sub_add_add_cancel] at ha
    linarith only [ha,abs_add_le (z:ℝ) z,hq,hz,mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg n)]
  rw [energy_diff,meridianK,show 5*r*(h*M.ρ*n)^2 =
    (h*M.ρ)^2 * (r*n) * (5*n) by ring]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hq (sq_nonneg _)) hs (abs_nonneg _)
    (mul_nonneg (sq_nonneg _) ((abs_nonneg _).trans hq))

lemma energy_ge (hq : q ∈ layer (2*(n:ℤ)) n (1/2) (1/4)) (M : Cylinder) (h : ℝ) (m : ℕ) :
    (meridianK M h n)^2/2 ≤ |energyAt M h m q.2 - energyAt M h m (2*n)| := by
  obtain ⟨hl,hu⟩ := layer_iff.mp hq
  unfold reach at hl hu
  have hd : 2*(n:ℝ) ≤ |(q.2:ℝ) + ↑(2*(n:ℤ))| := by
    refine le_trans ?_ (le_abs_self _)
    push_cast at hu ⊢
    linarith only [(abs_le.mp hu).1,Nat.cast_nonneg (α := ℝ) n]
  rw [energy_diff,meridianK,show (h*M.ρ*n)^2/2 =
    (h*M.ρ)^2 * ((1/2-1/4)*n) * (2*n) by ring]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hl.le (sq_nonneg _)) hd (by positivity)
    (mul_nonneg (sq_nonneg _) (abs_nonneg _))

end Corner.ModeGap
