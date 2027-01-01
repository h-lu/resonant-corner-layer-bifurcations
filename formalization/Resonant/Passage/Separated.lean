module
public import Resonant.Passage.Fine

@[expose] public noncomputable section
namespace Corner.Passage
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
open Rungs
variable {f₀ : ℕ → ℝ} {e g₀ B₀ p₀ τ D₀ : ℝ}


namespace Fine
variable (H : Fine v M L c C h)
include H

lemma external (hn : NearEnergy v M L c h n 0) (hj : j ≠ n) (τ : Bool) :
    3 * (h * gap v M) / 4 ≤ |L h j 0 τ - waveCompare v M h n 0| := by
  by_cases ht : |L h j 0 τ| ≤ 4*c
  · have he := H.sharp j 0 ⟨Or.inr rfl,Or.inr ⟨τ,ht⟩⟩ τ
    have hu := abs_sub_le (waveCompare v M h j 0) (L h j 0 τ) (waveCompare v M h n 0)
    rw [abs_sub_comm (waveCompare v M h j 0) (L h j 0 τ)] at hu
    linarith only [hu,H.distinct hn hj,he,H.error,H.positive]
  have hu := abs_sub (L h j 0 τ - waveCompare v M h n 0) (-waveCompare v M h n 0)
  rw [sub_neg_eq_add,sub_add_cancel,abs_neg] at hu
  linarith only [hu,H.band hn,H.short,H.pos,not_le.mp ht]

lemma separate (hn : NearEnergy v M L c h n 0) (hj : j ≠ n) (σ τ : Bool) :
    h * gap v M / 2 ≤ |L h j 0 τ - L h n 0 σ| := by
  have hu := abs_sub_le (L h j 0 τ) (L h n 0 σ) (waveCompare v M h n 0)
  linarith only [hu,H.external hn hj τ,H.sharp n 0 (H.lift hn) σ,H.error,H.positive]

lemma cubic (hn : |L h n 0 σ| ≤ h^3) : NearEnergy v M L c h n 0 :=
  ⟨Or.inr rfl,Or.inr ⟨σ,hn.trans (by linarith only [H.cube,H.short,H.pos])⟩⟩

lemma unique {τ : Bool} (hn : |L h n 0 σ| ≤ h^3) (hj : |L h j 0 τ| ≤ h^3) : j = n := by
  by_contra he
  linarith only [H.separate (H.cubic hn) he σ τ,hn,hj,abs_sub (L h j 0 τ) (L h n 0 σ),
    H.cube,H.positive]

lemma read (R : Azimuth.Spectrum v M h) (n : ℕ) (σ : Bool) :
    L h n 0 σ = R.val (ix n σ) := by
  have he := Azimuth.unique (H.labels n 0 σ) (R.labels n 0 σ)
  simpa [Azimuth.Spectrum.label,ix] using he

lemma covers (R : Azimuth.Spectrum v M h) (i : ℕ) :
    ∃ n σ, ix n σ = i ∧ L h n 0 σ = R.val i := by
  obtain ⟨n,σ,he⟩ := Azimuth.occurrence i
  have hi : ix n σ = i := by rw [ix,he,Nat.add_sub_cancel]
  exact ⟨n,σ,hi,by rw [H.read R,hi]⟩

end Fine


end Corner.Passage
