module
public import Resonant.ModeShell.Exterior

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

structure OpenDisk (R : Regime ι) (S : Scale) (M : Cylinder) (P N : ι → ℕ)
    (Z : ι → ℤ) (r b : ℝ) : Prop where
  pos : 0 < b
  inner : 2*b < r
  outer : r+2*b ≤ 1
  clear : Clear R S M P (core Z N (r+2*b))

lemma OpenDisk.guard (O : OpenDisk R S M P N Z₀ r b) :
    Guard R S M P N Z₀ r b :=
  ⟨O.pos,O.inner,O.outer,O.clear.subset (fun _ _ h => h.1)⟩

lemma OpenDisk.zone (O : OpenDisk R S M P N Z₀ r b) :
    Zone R S M P N (fun t => core Z₀ N (r+b*t)) := by
  have hl (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) : r+b*t ≤ r+2*b := by
    nlinarith only [O.pos,ht.2]
  constructor
  · intro t ht
    exact cover ((hl t ht).trans O.outer) _ _ _
  · intro t _ s _ hts
    exact ⟨_,sub_pos.mpr (add_lt_add_right (mul_lt_mul_of_pos_left hts O.pos) r),
      Eventually.of_forall fun _ => inside _ _ _ _⟩
  intro t ht
  exact O.clear.subset fun _ => increasing _ _ (hl t ht)

lemma OpenDisk.interior (O : OpenDisk R S M P N Z₀ r b) (E : Estimates v S M)
    (H : Large R N) (hz : Gaps R v M P) (hu : Centered R Z₀ U)
    (hi : Inverse R v M P U W) :
    Size R S M 0 (cut (core Z₀ N r) (fun i => place S (W i))) := by
  simpa only [mul_zero,add_zero] using O.zone.improve E H (hi.equation E hu.control.rapid)
    (hi.energy E hz hu.control) (fun _ _ => source_cost hu.control _ _ _)

lemma norm_split (S : Scale) (M : Cylinder) (h : ℝ) (I : Set Meridian.Index) (hf : rapidWave f) :
    waveNorm f ≤ (Real.sqrt period)⁻¹ *
      (normE M h (keep I (place S f)) + ‖J S.A (keep Iᶜ (place S f))‖) := by
  rw [le_inv_mul_iff₀ sqrt_period_pos,← ModeSource.rep_norm hf,← represented S hf]
  conv_lhs => rw [← keep_compl I (place S f),map_add]
  exact (norm_add_le _ _).trans (add_le_add_left (mass_le _ _ _) _)

lemma OpenDisk.control (O : OpenDisk R S M P N Z₀ r b) (E : Estimates v S M)
    (H : Large R N) (hz : Gaps R v M P) (hu : Centered R Z₀ U)
    (hi : Inverse R v M P U W) : Controlled R 0 W := by
  have ht := Budget.add (O.interior E H hz hu hi) (O.guard.mass E H hz hu hi 0)
  refine ⟨hi.rapid,(ht.scale (inv_nonneg.mpr sqrt_period_pos.le)).mono
    (fun _ => Quartic.wave_nonneg _) ?_⟩
  exact hi.rapid.mono fun _ hh => norm_split S M _ _ hh

end Corner.ModeShell
