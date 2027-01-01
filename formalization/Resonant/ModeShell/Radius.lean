module
public import Resonant.ModeLocal.Improve

@[expose] public noncomputable section
namespace Corner.ModeShell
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

def reach (z : ℤ) (q : Meridian.Index) := |(q.2:ℝ)-z|
def disk (z : ℤ) (n : ℕ) (t : ℝ) := {q | reach z q ≤ t*n}
def layer (z : ℤ) (n : ℕ) (r b : ℝ) := disk z n (r+b) \ disk z n (r-b)

lemma distance (z : ℤ) (p q : Meridian.Index) :
    reach z q ≤ reach z p + |(p.2:ℝ)-q.2| := by
  unfold reach
  have he := abs_sub_le (q.2:ℝ) (p.2:ℝ) (z:ℝ)
  rw [abs_sub_comm (p.2:ℝ) (q.2:ℝ),add_comm]
  exact he

lemma increasing (z : ℤ) (n : ℕ) (h : a ≤ b) : disk z n a ⊆ disk z n b :=
  fun _ hq => le_trans hq (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))

lemma layer_iff :
    q ∈ layer z n r b ↔ (r-b)*n < reach z q ∧ reach z q ≤ (r+b)*n := by
  simp only [layer,disk,Set.mem_sdiff,mem_ofPred_eq,not_le,and_comm]

lemma inside (z : ℤ) (n : ℕ) (a b : ℝ) :
    Apart (disk z n a) (disk z n b)ᶜ ((b-a)*n) := by
  intro p hp q hq
  change reach z p ≤ _ at hp
  change ¬ reach z q ≤ _ at hq
  rw [abs_sub_comm]
  linarith only [distance z p q,hp,lt_of_not_ge hq]

lemma between (z : ℤ) (n : ℕ) (r a b : ℝ) :
    Apart (layer z n r a) (layer z n r b)ᶜ ((b-a)*n) := by
  intro p hp q hq
  obtain ⟨hl,hu⟩ := layer_iff.mp hp
  rw [mem_compl_iff,layer_iff,not_and_or,not_lt,not_le] at hq
  rcases hq with hq|hq
  · linarith only [hl,hq,distance z q p]
  rw [abs_sub_comm]
  linarith only [hu,hq,distance z p q]

lemma cover (ht : t ≤ 1) (R : Regime ι) (Z : ι → ℤ) (N : ι → ℕ) :
    Covered R N (fun i => disk (Z i) (N i) t) := by
  refine ⟨fun i => Finset.Icc (Z i-N i) (Z i+N i),?_,?_⟩
  · filter_upwards with i
    rw [Int.card_Icc]
    omega
  filter_upwards with i q hq
  have hz := abs_le.mp (show |(q.2:ℝ) - (Z i:ℝ)| ≤ N i by
    simpa only [disk,mem_ofPred_eq,reach,one_mul] using increasing (Z i) (N i) ht hq)
  rw [Finset.mem_Icc]
  constructor
  · exact_mod_cast (show (Z i:ℝ)-(N i:ℝ) ≤ (q.2:ℝ) by linarith only [hz.1])
  exact_mod_cast (show (q.2:ℝ) ≤ (Z i:ℝ)+(N i:ℝ) by linarith only [hz.2])

end Corner.ModeShell
