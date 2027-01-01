module
public import Resonant.ModePolar.Products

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

lemma expansion (D : Quartic.Allowed v M h m) (hf : rapidWave f)
    (h₁ : ModeProduct.Mixed v M h 0 (sourceK M h f) (sourceW M h f) δ)
    (h₂ : ModeProduct.Mixed v M h (2*m) (sourceK M h f) (sourceW M h f) δ)
    (α β : ℂ) :
    ∃ Q, RealQuartic v M h m (twoWave f α β) Q ∧
      |Q - quartic (ModeProduct.self v M h m f) (joint v M h m f) α β| ≤
        36*δ*(‖α‖+‖β‖)^4 := by
  obtain ⟨hf₁,hf₂⟩ := Quartic.sources D.valid hf
  obtain ⟨a₁,a₂,a₃⟩ := sizesK α β
  obtain ⟨b₁,b₂,b₃⟩ := sizesW α β
  obtain ⟨p,hp,ha⟩ := evaluated D.calibration D.valid D.zero hf₁ hf₂ (realK ..) h₁ a₁ a₂ a₃
  obtain ⟨q,hq,hb⟩ := evaluated D.calibration D.valid D.twice hf₁ hf₂ (realK ..) h₂ b₁ b₂ b₃
  rw [← squareK] at hp
  rw [← squareW] at hq
  refine ⟨_,⟨p,q,hp,hq,rfl⟩,?_⟩
  rw [ModeProduct.self,joint,← combine]
  rw [abs_le] at ha hb ⊢
  unfold cap at ha hb
  constructor <;> linarith only [ha,hb]

lemma quartic_law (D : Setting v S M L ψ) :
    ∀ K > (0 : ℝ), ∃ a > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ n m, CenterAt L h n m →
      ∀ u w, ∃ Q, RealQuartic v M h m (twoWave (ψ h n m) u w) Q ∧
        |Q - quartic (coeffB v M ψ h n m) (coeffC v M ψ h n m) u w| ≤
          a*h^K*(‖u‖+‖w‖)^4 := by
  intro K _
  refine ⟨36,by norm_num,?_⟩
  filter_upwards [Quartic.centers D.cal D.smooth D.torus D.waves D.split,ModeProduct.cross D K]
    with h hi hj n m hc
  exact expansion (hi _ _ hc).1 (hi _ _ hc).2 (hj _ _ hc).1 (hj _ _ hc).2

end Corner.ModePolar
