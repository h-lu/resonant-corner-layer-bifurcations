module
public import Resonant.ModeProduct.Envelope

@[expose] public noncomputable section
namespace Corner.ModeProduct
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

def solve (v : Normal) (M : Cylinder) (h : ℝ) (m : ℕ) (f : Wave) :=
  Classical.epsilon (CInverse v M h m f)

def moment (v : Normal) (M : Cylinder) (h : ℝ) (m : ℕ) (f : Wave) :=
  (bracket f (solve v M h m f)).re

def self (v : Normal) (M : Cylinder) (h : ℝ) (m : ℕ) (f : Wave) :=
  -4 * moment v M h 0 (sourceK M h f) - 2 * moment v M h (2*m) (sourceW M h f)

def joint (v : Normal) (M : Cylinder) (h : ℝ) (m : ℕ) (f : Wave) :=
  -4 * (moment v M h 0 (sourceK M h f) + moment v M h 0 (sourceW M h f) +
    moment v M h (2*m) (sourceK M h f))

def coeffB (v : Normal) (M : Cylinder) (ψ : Traveling) (h : ℝ) (n m : ℕ) :=
  self v M h m (ψ h n m)
def coeffC (v : Normal) (M : Cylinder) (ψ : Traveling) (h : ℝ) (n m : ℕ) :=
  joint v M h m (ψ h n m)

lemma solved (hv : Calibrated v) (hd : Strip.Valid M h) (hz : Gap v M h m) (hf : rapidWave f) :
    CInverse v M h m f (solve v M h m f) := by
  obtain ⟨_,⟨u,hu,_⟩,_⟩ := Quartic.pairing hv hd hz.regular hf
  exact Classical.epsilon_spec ⟨u,hu⟩

lemma solved_along (E : Estimates v S M) (hz : Gaps R v M P)
    (hf : ∀ᶠ i in R.l, rapidWave (U i)) :
    Inverse R v M P U (fun i => solve v M (R.h i) (P i) (U i)) := by
  filter_upwards [R.down.eventually (Strip.valid E.smooth),hz,hf] with i hi hj hk
  exact solved E.cal hi hj hk

lemma evaluated (D : Realization v M h m) (hf : rapidWave f)
    (hi : CInverse v M h m f (solve v M h m f)) :
    bracket f (solve v M h m f) = (moment v M h m f:ℂ) :=
  Quartic.real_value D hf hi

lemma paired (hv : Calibrated v) (hd : Strip.Valid M h) (hz : Gap v M h m) (hf : rapidWave f) :
    pairingValue v M h m f (moment v M h m f) := by
  obtain ⟨S,hs⟩ := Meridian.scale hv.lower
  have hi := solved hv hd hz hf
  exact ⟨_,hi,evaluated ((hd.bound S).data hs m) hf hi⟩

lemma coefficients (D : Quartic.Allowed v M h m) (hf : rapidWave f) :
    Coefficients v M h m f (self v M h m f) (joint v M h m f) := by
  obtain ⟨hk,hw⟩ := Quartic.sources D.valid hf
  exact ⟨_,_,_,_,paired D.calibration D.valid D.zero hk,paired D.calibration D.valid D.zero hw,
    paired D.calibration D.valid D.twice hk,paired D.calibration D.valid D.twice hw,rfl,rfl⟩

lemma centers (D : Setting v S M L ψ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n m, CenterAt L h n m →
      Coefficients v M h m (ψ h n m) (coeffB v M ψ h n m) (coeffC v M ψ h n m) := by
  filter_upwards [Quartic.centers D.cal D.smooth D.torus D.waves D.split] with h hi n m hc
  exact coefficients (hi n m hc).1 (hi n m hc).2

end Corner.ModeProduct
