module
public import Resonant.ModePolar.Term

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

def three (f g : Wave) (α₁ α₂ α₃ : ℂ) :=
  α₁ • f + α₂ • g + α₃ • star g

def main (p₁ p₂ : ℝ) (α₁ α₂ α₃ : ℂ) :=
  ‖α₁‖^2*p₁ + (‖α₂‖^2 + ‖α₃‖^2)*p₂

lemma mixed_estimate (hf : rapidWave f) (hg : rapidWave g) (he : ‖bracket g f‖ ≤ δ)
    (ha : ‖α‖ ≤ A) (hb : ‖β‖ ≤ A) :
    ‖bracket (β • g) (α • f)‖ ≤ A^2*δ := by
  rw [left_mul hg (smul_rapid hf _),bracket_mul hg hf,← mul_assoc,norm_mul,norm_mul,
    Complex.norm_conj,sq]
  exact mul_le_mul (mul_le_mul hb ha (norm_nonneg _) ((norm_nonneg _).trans hb)) he
    (norm_nonneg _) (mul_self_nonneg _)

lemma estimate (D : Realization v M h m)
    (H : Term v M h m f₁ g₁ p₁) (J : Term v M h m f₂ g₂ p₂) (hr : star f₁ = f₁)
    (h₁ : ‖bracket g₂ f₁‖ ≤ δ) (h₂ : ‖bracket g₂ (star f₂)‖ ≤ δ)
    (ha : ‖α₁‖ ≤ A) (hb : ‖α₂‖ ≤ A) (hc : ‖α₃‖ ≤ A) :
    ∃ p, pairingValue v M h m (three f₁ f₂ α₁ α₂ α₃) p ∧
      |p - main p₁ p₂ α₁ α₂ α₃| ≤ 6*A^2*δ := by
  have h₃ : ‖bracket (star g₂) f₁‖ ≤ δ := by
    have hx := Packets.bracket_star g₂ f₁
    rw [hr] at hx
    rw [hx,Complex.norm_conj]
    exact h₁
  have h₄ : ‖bracket (star g₂) f₂‖ ≤ δ := by
    have hx := Packets.bracket_star g₂ (star f₂)
    rw [star_star] at hx
    rw [hx,Complex.norm_conj]
    exact h₂
  have ha' := H.scale D α₁
  have hb' := J.scale D α₂
  have hc' := J.starred.scale D α₃
  refine ⟨_,((ha'.add hb' D).add hc' D).value,?_⟩
  have h₅ := abs_le.mp ((Complex.abs_re_le_norm _).trans
    (mixed_estimate H.rapid J.inverse.1 h₁ ha hb))
  have h₆ := abs_le.mp ((Complex.abs_re_le_norm _).trans
    (mixed_estimate H.rapid J.starred.inverse.1 h₃ ha hc))
  have h₇ := abs_le.mp ((Complex.abs_re_le_norm _).trans
    (mixed_estimate J.rapid J.starred.inverse.1 h₄ hb hc))
  rw [bracket_add hc'.inverse.1 ha'.rapid hb'.rapid,Complex.add_re,main]
  exact abs_le.mpr (by constructor <;> linarith only [h₅,h₆,h₇])

lemma evaluated (hv : Calibrated v) (hd : Strip.Valid M h) (hz : Gap v M h m)
    (hf : rapidWave f) (hg : rapidWave g) (hr : star f = f)
    (hm : ModeProduct.Mixed v M h m f g δ)
    (ha : ‖α₁‖ ≤ A) (hb : ‖α₂‖ ≤ A) (hc : ‖α₃‖ ≤ A) :
    ∃ p, pairingValue v M h m (three f g α₁ α₂ α₃) p ∧
      |p - main (moment v M h m f) (moment v M h m g) α₁ α₂ α₃| ≤ 6*A^2*δ := by
  obtain ⟨S,hs⟩ := Meridian.scale hv.lower
  exact estimate ((hd.bound S).data hs m) (term hv hd hz hf) (term hv hd hz hg) hr
    hm.first hm.second ha hb hc

end Corner.ModePolar
