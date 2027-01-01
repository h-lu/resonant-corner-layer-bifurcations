module
public import Resonant.ModeTrial.Weak

@[expose] public noncomputable section
namespace Corner.ModeTrial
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
open ModeProduct (solve moment)
open Quartic (bracket_add bracket_mul bracket_conj inverse_symm)
variable {F G₀ : Line} {a₀ : ℝ → ℂ} {p₀ : ℝ}

def density (M : Cylinder) := avg (fun x => Nzero M x ^ 2)

lemma diag (hr : Carrier.Response v t p₀ F) (M : Cylinder) :
    bracket (ModeProduct.leading v M) (tensor F (Carrier.weight M)) =
      ((density M * p₀:ℝ):ℂ) := by
  have he (x : ℝ) : ‖Carrier.weight M x‖^2 = Nzero M x ^ 2 := by
    rw [Carrier.weight,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [ModeProduct.leading,hr.diag he,density,Complex.ofReal_mul,mul_comm]

lemma comparison (hf : rapidWave f) (hg : rapidWave g) (he : rapidWave e)
    (hh : rapidWave f₁) :
    (bracket f f₁).re - (bracket g e).re =
      (bracket f₁ (f-g) + bracket (f-g) e - (bracket f e - bracket f₁ g)).re := by
  rw [Quartic.bracket_sub hh hf hg,SlowTrial.first_difference hf hg he,
    ← bracket_conj hf hh]
  simp only [Complex.add_re,Complex.sub_re,Complex.conj_re]
  ring

lemma pairing_limit (D : Estimates v S M) (hl : ScaleLimit R v M P Z₀ t)
    (hm : ModeProduct.Model R v M Z₀ U) (hw : Controlled R 0 W)
    (hi : Inverse R v M P U W) (hr : Carrier.Response v t p₀ F) :
    Tendsto (fun i => (bracket (U i) (W i)).re) R.l (𝓝 (density M * p₀)) := by
  have hg := Carrier.tensor_ok hr.radial (Carrier.nzero D.smooth)
  have hf : rapidWave (ModeProduct.leading v M) :=
    Carrier.tensor_ok (Carrier.source_rapid D.cal) (Carrier.nzero D.smooth)
  have ht := limit D hl (response hr M) hf hg hm.center.control hw hi
  have hx := hm.error
  have h₁ := vanishing (hw.pair hx (d := 3))
  have h₂ := vanishing (hx.pair (shifted R Z₀ hg) (d := 3))
  have hb := (Complex.continuous_re.tendsto _).comp ((h₁.add h₂).sub ht)
  rw [add_zero,sub_zero,Complex.zero_re] at hb
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have hn := hb.norm
  rw [norm_zero] at hn
  refine hn.congr' ?_
  filter_upwards [hm.center.control.rapid,hi.rapid] with i hu hh
  simp only [Function.comp_apply]
  rw [← comparison hu (spin_rapid hf _) (spin_rapid hg _) hh,spin_pair,diag hr,
    Complex.ofReal_re]

lemma nonresonant (D : Estimates v S M) (hl : ScaleLimit R v M P Z₀ t)
    (H : Large R N) (hz : Gaps R v M P) (hm : ModeProduct.Model R v M Z₀ U)
    (ho : OpenDisk R S M P N Z₀ r b)
    (ht : 0 ≤ t) (hn : t ≠ 1) (hp : ResolventMoment v t p₀) :
    Tendsto (fun i => moment v M (R.h i) (P i) (U i)) R.l (𝓝 (density M * p₀)) := by
  obtain ⟨F,hr⟩ := Carrier.response D.cal ht hn hp
  have hi := ModeProduct.solved_along D hz hm.center.control.rapid
  exact pairing_limit D hl hm (ho.control D H hz hm.center hi) hi hr

end Corner.ModeTrial
