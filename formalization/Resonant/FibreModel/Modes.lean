module
public import Resonant.FibreModel.Spin
public import Resonant.ModeProduct.Center
public import Resonant.ModeProduct.Envelope
public import Resonant.ModeProduct.Pairings
public import Resonant.ModeProduct.Mixed

@[expose] public noncomputable section
set_option linter.concreteInstances false
variable [warp : Corner.FibreGauge.Warp]

-- Fibre-weighted version of Resonant.ModeProduct.Center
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
open SlowSource (axial_rhs partner)
open SlowDemod (envelope)
open Carrier (forcingLine)

def axial_forcing (σ : Bool) (M : Cylinder) (R : Regime ι) (U : ι → Wave) :=
  fun i => axial_rhs σ M (R.h i) (U i)

def axial_leading (v : Normal) (M : Cylinder) := tensor (forcingLine v) (Carrier.axial_weight M)

structure AxialModel (R : Regime ι) (v : Normal) (M : Cylinder) (Z : ι → ℤ) (U : ι → Wave) : Prop where
  center : Centered R Z U
  error : Controlled R 3 (fun i => U i - spin (Z i) (axial_leading v M))

lemma axial_spin_mult (M : Cylinder) (h : ℝ) (z : ℤ) (f : Wave) :
    Carrier.axial_mult M h (spin z f) = spin z (Carrier.axial_mult M h f) := by
  funext r x
  simp only [Carrier.axial_mult,spin,mul_left_comm]

lemma axial_rhs_spin (M : Cylinder) (h : ℝ) (z : ℤ) (σ : Bool) (f : Wave) :
    axial_rhs σ M h (spin z f) =
      spin (if σ then 2*z else 0) (axial_rhs σ M h f) := by
  rw [SlowSource.axial_rhs_eq,SlowSource.axial_rhs_eq]
  cases σ
  · change Carrier.axial_mult _ _ (spin z f * star (spin z f)) = spin 0 _
    rw [spin_star,spin_mul,add_neg_cancel,axial_spin_mult]
    rfl
  change Carrier.axial_mult _ _ (spin z f * spin z f) = spin (2*z) _
  rw [spin_mul,axial_spin_mult,two_mul]
  rfl

lemma axial_derived (R : Regime ι) (ψ : Traveling) (N m₀ : ι → ℕ) (M : Cylinder)
    (σ : Bool) (i : ι) :
    axial_forcing σ M R (SlowDemod.wave R ψ N m₀) i =
      spin (carrier σ N i) (axial_forcing σ M R (envelope R ψ N m₀) i) := by
  have he := axial_rhs_spin M (R.h i) (N i:ℤ) σ (envelope R ψ N m₀ i)
  rw [spin_cast,envelope,CubicDecay.tone_cancel] at he
  cases σ <;> exact he

lemma axial_centered (D : SlowDemod.Family v M L ψ c C) (hw : SlowDemod.Window R v M L c N m₀) (σ : Bool) :
    Centered R (carrier σ N) (axial_forcing σ M R (SlowDemod.wave R ψ N m₀)) := by
  refine ⟨axial_forcing σ M R (envelope R ψ N m₀),?_,Eventually.of_forall (axial_derived R ψ N m₀ M σ)⟩
  unfold axial_forcing
  simp only [SlowSource.axial_rhs_eq]
  have hs := SlowDemod.slow D hw
  exact (hs.mul (partner_slow hs σ)).axial_source D.smooth
end Corner.ModeProduct

-- Fibre-weighted version of Resonant.ModeProduct.Envelope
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
open SlowSource (axial_rhs partner)
open SlowDemod (envelope)
open Carrier (forcingLine)

lemma axial_main (v : Normal) (M : Cylinder) (σ : Bool) :
    Carrier.axial_base M (Ripple.ground v * partner σ (Ripple.ground v)) = axial_leading v M := by
  funext z x
  change Carrier.axial_weight M x * ((v.φ z:ℂ) * partner σ (Ripple.ground v) z x) =
    ((v.φ z ^ 2:ℝ):ℂ) * Carrier.axial_weight M x
  cases σ <;> simp [partner,Ripple.ground,Envelope.toWave,Envelope.row] <;> ring

lemma axial_replace (hm : ModelSmooth M) (hv : Calibrated v) (hu : Slow R U)
    (he : Controlled R 3 (fun i => U i - Ripple.ground v)) (σ : Bool) :
    Controlled R 3 (fun i => axial_forcing σ M R U i - axial_leading v M) := by
  have hg := (SlowDemod.constant R (Ripple.ground_ok hv)).slow
  have ht := SlowSource.axial_mult hm (product hu hg he σ)
  have hk := SlowDemod.bounded (hg.mul (partner_slow hg σ)).base
  have hl := SlowSource.axial_mult_error hm hk
  refine (ht.add (hl.lower (by decide))).congr (Eventually.of_forall fun i => ?_)
  rw [axial_forcing,SlowSource.axial_rhs_eq,← axial_main v M σ]
  funext z x
  simp only [Pi.add_apply,Pi.sub_apply,Carrier.axial_mult]
  ring

lemma axial_model (D : Setting v S M L ψ) (h : ModeGap.Along R L N m₀) (σ : Bool) :
    AxialModel R v M (carrier σ N) (axial_forcing σ M R (SlowDemod.wave R ψ N m₀)) := by
  obtain ⟨c,C,H⟩ := SlowDemod.family D.cal D.smooth D.torus D.waves
  have hw := ModeGap.window D h H.pos
  have ht := axial_replace D.smooth D.cal (SlowDemod.slow H hw) (small H (ModeGap.high D h) hw) σ
  refine ⟨axial_centered H hw σ,?_,ht.norm.congr ?_⟩
  · filter_upwards [ht.rapid] with i hi
    rw [axial_derived,spin_sub]
    exact spin_rapid hi _
  filter_upwards with i
  rw [axial_derived,spin_sub,spin_norm]
end Corner.ModeProduct

-- Fibre-weighted version of Resonant.ModeProduct.Pairings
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

def axial_self (v : Normal) (M : Cylinder) (h : ℝ) (m : ℕ) (f : Wave) :=
  -4 * moment v M h 0 (axial_sourceK M h f) - 2 * moment v M h (2*m) (axial_sourceW M h f)

def axial_joint (v : Normal) (M : Cylinder) (h : ℝ) (m : ℕ) (f : Wave) :=
  -4 * (moment v M h 0 (axial_sourceK M h f) + moment v M h 0 (axial_sourceW M h f) +
    moment v M h (2*m) (axial_sourceK M h f))

def axial_coeffB (v : Normal) (M : Cylinder) (ψ : Traveling) (h : ℝ) (n m : ℕ) :=
  axial_self v M h m (ψ h n m)

def axial_coeffC (v : Normal) (M : Cylinder) (ψ : Traveling) (h : ℝ) (n m : ℕ) :=
  axial_joint v M h m (ψ h n m)

lemma axial_coefficients (D : Quartic.Allowed v M h m) (hf : rapidWave f) :
    AxialCoefficients v M h m f (axial_self v M h m f) (axial_joint v M h m f) := by
  obtain ⟨hk,hw⟩ := Quartic.axial_sources D.valid hf
  exact ⟨_,_,_,_,paired D.calibration D.valid D.zero hk,paired D.calibration D.valid D.zero hw,
    paired D.calibration D.valid D.twice hk,paired D.calibration D.valid D.twice hw,rfl,rfl⟩

lemma axial_centers (D : Setting v S M L ψ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n m, CenterAt L h n m →
      AxialCoefficients v M h m (ψ h n m) (axial_coeffB v M ψ h n m) (axial_coeffC v M ψ h n m) := by
  filter_upwards [Quartic.centers D.cal D.smooth D.torus D.waves D.split] with h hi n m hc
  exact axial_coefficients (hi n m hc).1 (hi n m hc).2
end Corner.ModeProduct

-- Fibre-weighted version of Resonant.ModeProduct.Mixed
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

lemma axial_cross (D : Setting v S M L ψ) (a : ℝ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n m, CenterAt L h n m →
      let f := axial_sourceK M h (ψ h n m)
      let g := axial_sourceW M h (ψ h n m)
      Mixed v M h 0 f g (h^a) ∧ Mixed v M h (2*m) f g (h^a) := by
  apply all_centers D
  intro R _ N m₀ s h ht
  have h₁ : Centered R 0 (axial_forcing false M R (SlowDemod.wave R ψ N m₀)) :=
    (axial_model D h false).center
  have h₂ : Centered R (twice N) (axial_forcing true M R (SlowDemod.wave R ψ N m₀)) :=
    (axial_model D h true).center
  obtain ⟨r,b,hg⟩ := ht.first_guard D.toEstimates
  obtain ⟨t,c,ho⟩ := ht.both_limit.two D.toEstimates ht.bound (by norm_num)
  exact (mixed D.toEstimates ht.large ht.gap₀ hg h₁ h₂ a).and
    (mixed D.toEstimates ht.large ht.gap₂ ho.guard h₁ h₂ a)
end Corner.ModeProduct
