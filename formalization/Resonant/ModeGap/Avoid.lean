module
public import Resonant.ModeGap.Symbol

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

def ScaleLimit (R : Regime ι) (v : Normal) (M : Cylinder) (P : ι → ℕ)
    (Z : ι → ℤ) (t : ℝ) :=
  Tendsto (fun i => energyAt M (R.h i) (P i) (Z i)) R.l (𝓝 (v.a*t))

def BoundedK (R : Regime ι) (M : Cylinder) (N : ι → ℕ) :=
  ∃ A > 0, ∀ᶠ i in R.l, (meridianK M (R.h i) (N i))^2 ≤ A

lemma choose_width (hA : 0 < A) (hδ : 0 < δ) :
    ∃ b > 0, 6*b ≤ 1 ∧ 5*(6*b)*A ≤ δ := by
  refine ⟨min (1/6) (δ/(30*A)),by positivity,?_,?_⟩
  · linarith only [min_le_left ((1:ℝ)/6) (δ/(30*A))]
  have he := (le_div_iff₀ (show 0 < 30*A by positivity)).mp
    (min_le_right ((1:ℝ)/6) (δ/(30*A)))
  linarith only [he]

lemma ScaleLimit.disk (hl : ScaleLimit R v M P Z₀ t) (E : Estimates v S M)
    (hk : BoundedK R M N) (hz : ∀ᶠ i in R.l, |(Z₀ i:ℝ)| ≤ 2*N i) (ht : t ≠ 1) :
    ∃ r b, OpenDisk R S M P N Z₀ r b := by
  have ha := E.cal.a_pos
  have hne : v.a*t-v.a ≠ 0 := sub_ne_zero.mpr fun he =>
    ht (mul_left_cancel₀ ha.ne' (by rw [he,mul_one]))
  let δ := |v.a*t-v.a|/3
  have hd : 0 < δ := div_pos (abs_pos.mpr hne) (by norm_num)
  obtain ⟨A,hA,hk⟩ := hk
  obtain ⟨b,hb,hb₁,hb₂⟩ := choose_width hA hd
  have hr : 4*b+2*b ≤ 1 := by linarith only [hb₁]
  refine ⟨4*b,b,hb,by linarith only [hb],hr,full E hd ?_⟩
  have hp : 2*δ < |v.a*t-v.a| := by unfold δ at *; linarith only [hd]
  filter_upwards [hk,hz,((Tendsto.sub_const hl v.a).abs.eventually (lt_mem_nhds hp))]
    with i hi hj hh q hq
  have he := (energy_le hj hr hq M (R.h i) (P i)).trans
    (mul_le_mul_of_nonneg_left hi (by positivity))
  have hu := abs_sub_le (energyAt M (R.h i) (P i) (Z₀ i))
    (energyAt M (R.h i) (P i) q.2) v.a
  rw [abs_sub_comm (energyAt M (R.h i) (P i) (Z₀ i)) (energyAt M (R.h i) (P i) q.2)] at hu
  change 2*δ < |energyAt M (R.h i) (P i) (Z₀ i)-v.a| at hh
  linarith only [he,hu,hh,hb₂]

lemma ScaleLimit.zero (hl : ScaleLimit R v M P 0 t) (E : Estimates v S M)
    (hk : BoundedK R M N) (ht : t ≠ 1) : ∃ r b, OpenDisk R S M P N 0 r b :=
  hl.disk E hk (Eventually.of_forall fun _ => by simp) ht

lemma twice_size (N : ι → ℕ) (i : ι) : |(twice N i:ℝ)| ≤ 2*N i := by
  simp [twice,abs_of_nonneg]

lemma ScaleLimit.two (hl : ScaleLimit R v M P (twice N) t) (E : Estimates v S M)
    (hk : BoundedK R M N) (ht : t ≠ 1) : ∃ r b, OpenDisk R S M P N (twice N) r b :=
  hl.disk E hk (Eventually.of_forall (twice_size N)) ht

lemma ScaleLimit.pole (hl : ScaleLimit R v M P (twice N) 1) (E : Estimates v S M)
    (hk : Tendsto (fun i => meridianK M (R.h i) (N i) ^ 2) R.l (𝓝 κ))
    (hp : 0 < κ) : Guard R S M P N (twice N) (1/2) (1/8) := by
  refine ⟨by norm_num,by norm_num,by norm_num,full E (show 0 < κ/8 by positivity) ?_⟩
  unfold ScaleLimit at hl
  rw [mul_one] at hl
  filter_upwards [hk.eventually (lt_mem_nhds (show κ/2 < κ by linarith)),
    (Metric.tendsto_nhds.mp hl) (κ/8) (by positivity)] with i h₁ h₂ q hq
  change κ/2 < meridianK M (R.h i) (N i) ^ 2 at h₁
  have hs : q ∈ layer (2*(N i:ℤ)) (N i) (1/2) (1/4) := by
    norm_num [edge,twice] at hq ⊢
    exact hq
  have he := energy_ge hs M (R.h i) (P i)
  have hu := abs_sub_le (energyAt M (R.h i) (P i) q.2) v.a
    (energyAt M (R.h i) (P i) (2*N i))
  rw [abs_sub_comm v.a] at hu
  rw [Real.dist_eq] at h₂
  unfold twice at h₂
  linarith only [h₁,h₂,he,hu]

end Corner.ModeGap
