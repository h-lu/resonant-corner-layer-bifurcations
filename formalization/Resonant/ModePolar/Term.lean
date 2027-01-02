module
public import Resonant.ModeProduct.Mixed

@[expose] public noncomputable section
namespace Corner.ModePolar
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
open ModeProduct (solve moment joint coeffB coeffC)
open Quartic (bracket_add bracket_mul bracket_conj inverse_symm)
variable {f₃ g₃ : Wave} {α₁ α₂ α₃ : ℂ} {p₁ p₂ p₃ : ℝ}

structure Term (v : Normal) (M : Cylinder) (h : ℝ) (m : ℕ) (f g : Wave) (p : ℝ) : Prop where
  rapid : rapidWave f
  inverse : CInverse v M h m f g
  scalar : bracket f g = (p:ℂ)

lemma Term.value (H : Term v M h m f g p₁) : pairingValue v M h m f p₁ := ⟨g,H.inverse,H.scalar⟩

lemma term (hv : Calibrated v) (hd : Strip.Valid M h) (hz : Gap v M h m) (hf : rapidWave f) :
    Term v M h m f (solve v M h m f) (moment v M h m f) := by
  have hi := ModeProduct.solved hv hd hz hf
  obtain ⟨S,hs⟩ := Meridian.scale hv.lower
  exact ⟨hf,hi,ModeProduct.evaluated ((hd.bound S).data hs m) hf hi⟩

lemma Term.starred (H : Term v M h m f g p₁) :
    Term v M h m (star f) (star g) p₁ := by
  refine ⟨star_rapid H.rapid,⟨star_rapid H.inverse.1,?_,H.inverse.2.2⟩,?_⟩
  · intro u hu
    have hh := congrArg (starRingEnd ℂ) (H.inverse.2.1 _ (star_rapid hu))
    rw [cylinderForm,← Packets.form_star,← Packets.conj_wave (star_rapid hu),
      ← Packets.conj_wave H.inverse.1,← Packets.bracket_star,star_star] at hh
    exact hh
  rw [Packets.bracket_star,H.scalar,Complex.conj_ofReal]

lemma left_mul (hf : rapidWave f) (hg : rapidWave g) (α : ℂ) :
    bracket (α • f) g = conj α * bracket f g := by
  rw [← bracket_conj hg (smul_rapid hf _),bracket_mul hg hf,map_mul,bracket_conj hg hf]

lemma left_add (hf : rapidWave f) (hg : rapidWave g) (he : rapidWave e) :
    bracket (f + g) e = bracket f e + bracket g e := by
  rw [← bracket_conj he (add_rapid hf hg),bracket_add he hf hg,map_add,
    bracket_conj he hf,bracket_conj he hg]

lemma Term.scale (H : Term v M h m f g p₁) (D : Realization v M h m) (α : ℂ) :
    Term v M h m (α • f) (α • g) (‖α‖^2*p₁) := by
  refine ⟨smul_rapid H.rapid _,⟨smul_rapid H.inverse.1 _,?_,H.inverse.2.2⟩,?_⟩
  · intro u hu
    rw [Quartic.form_mul D hu H.inverse.1,H.inverse.2.1 u hu,bracket_mul hu H.rapid]
  rw [left_mul H.rapid (smul_rapid H.inverse.1 _),bracket_mul H.rapid H.inverse.1,H.scalar,
    ← mul_assoc,mul_comm (conj α),Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_mul]

lemma Term.add (H : Term v M h m f₁ g₁ p₁) (J : Term v M h m f₂ g₂ p₂)
    (D : Realization v M h m) :
    Term v M h m (f₁ + f₂) (g₁ + g₂) (p₁+p₂+2*(bracket g₂ f₁).re) := by
  refine ⟨add_rapid H.rapid J.rapid,⟨add_rapid H.inverse.1 J.inverse.1,?_,H.inverse.2.2⟩,?_⟩
  · intro u hu
    rw [Quartic.form_add D hu H.inverse.1 J.inverse.1,H.inverse.2.1 u hu,J.inverse.2.1 u hu,
      bracket_add hu H.rapid J.rapid]
  rw [left_add H.rapid J.rapid (add_rapid H.inverse.1 J.inverse.1),
    bracket_add H.rapid H.inverse.1 J.inverse.1,bracket_add J.rapid H.inverse.1 J.inverse.1,
    H.scalar,J.scalar,← inverse_symm D J.rapid J.inverse H.inverse,
    ← bracket_conj J.inverse.1 H.rapid,Complex.ofReal_add,Complex.ofReal_add,
    ← Complex.add_conj]
  ring

end Corner.ModePolar
