module
public import Resonant.ModeTrial.Remainder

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

lemma test (hv : Calibrated v) (hd : Strip.Valid M h) (hs : S.L.potential = v.lower)
    (he : Axial v μ g e) (hg : rapidWave g) (hw : rapidWave e)
    (hr : rapidWave (rest M h z e)) (hf : rapidWave f) (hi : CInverse v M h m f f₁) :
    bracket f (spin z e) - bracket f₁ (spin z g) =
      ((energyAt M h m z - μ:ℝ):ℂ) * bracket f₁ (spin z e) +
      (bracket f₁ (rest M h z e) + SlowEnergy.change S M h 0 f₁ (spin z e)) := by
  have D := (hd.bound S).data hs m
  have ho : rapidWave (output M h z μ g e) :=
    add_rapid (add_rapid (spin_rapid hg _) (smul_rapid (spin_rapid hw _) _)) hr
  have ht := SlowTrial.decomposition hv hd hs hi.1 (spin_rapid hw z) m
  rw [← Quartic.form_conj D (spin_rapid hw z) hi.1,hi.2.1 _ (spin_rapid hw z),
    bracket_conj (spin_rapid hw z) hf,
    Carrier.Strong.apply hs ho (spin_rapid hw z) (he.strong hw M h z) hi.1,output,
    bracket_add hi.1 (add_rapid (spin_rapid hg _) (smul_rapid (spin_rapid hw _) _)) hr,
    bracket_add hi.1 (spin_rapid hg _) (smul_rapid (spin_rapid hw _) _),
    bracket_mul hi.1 (spin_rapid hw _)] at ht
  rw [ht,energyAt,off]
  push_cast
  ring

lemma vanishing (h : Budget R d (fun i => ‖A₀ i‖)) (hd : 0 < d := by decide) :
    Tendsto A₀ R.l (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr (h.tends hd)

lemma offset_limit (hl : ScaleLimit R v M P Z₀ t) (hu : Budget R 0 (fun i => ‖A₀ i‖)) :
    Tendsto (fun i => ((energyAt M (R.h i) (P i) (Z₀ i) - t*v.a:ℝ):ℂ) * A₀ i)
      R.l (𝓝 0) := by
  obtain ⟨C,hC,hb⟩ := hu
  have ht := ((Tendsto.sub_const hl (t*v.a)).abs).mul_const C
  rw [mul_comm t,sub_self,abs_zero,zero_mul] at ht
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun _ => norm_nonneg _) ?_)
  filter_upwards [hb] with i hi
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_comm t v.a]
  rw [zpow_zero,mul_one] at hi
  exact mul_le_mul_of_nonneg_left hi.2 (abs_nonneg _)

lemma limit (D : Estimates v S M) (hl : ScaleLimit R v M P Z₀ t)
    (he : Axial v (t*v.a) f g) (hf : rapidWave f) (hg : rapidWave g)
    (hu : Controlled R 0 U) (hw : Controlled R 0 W) (hi : Inverse R v M P U W) :
    Tendsto (fun i => bracket (U i) (spin (Z₀ i) g) - bracket (W i) (spin (Z₀ i) f))
      R.l (𝓝 0) := by
  obtain ⟨_,hG⟩ := D.ground
  have hx := shifted R Z₀ hg
  have hs := SlowTrial.strong_size hG.potential hx (bound_output hl hf hg (t*v.a))
    (Eventually.of_forall fun _ => he.strong hg _ _ _)
  have hp := SlowTrial.change_cost D hw.rapid hx.rapid (SlowTrial.inverse_size D hw hu hi)
    hs (d := 9)
  have hr := bound_rest hl hg
  have ht := offset_limit hl (hw.pair hx)
  have hb := ht.add ((vanishing (hw.pair hr (d := 10))).add (vanishing hp))
  rw [add_zero,add_zero] at hb
  refine hb.congr' ?_
  filter_upwards [R.down.eventually (Strip.valid D.smooth),hr.rapid,hu.rapid,hi]
    with i hd hh hj hk
  exact (test D.cal hd hG.potential he hf hg hh hj hk).symm

end Corner.ModeTrial
