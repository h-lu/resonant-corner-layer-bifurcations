module
public import Resonant.ModeProduct.Center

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

lemma ratio (hm : ModelSmooth M) (H : Large R N) :
    Budget R 3 (fun i => R.h i / meridianK M (R.h i) (N i)) := by
  have hp := hm.1
  refine (H.inv.scale (inv_nonneg.mpr hp.le)).congr ?_
  filter_upwards [R.pos,H.pos] with i hi hj
  rw [meridianK]
  field_simp

lemma small (D : SlowDemod.Family v M L ψ c C) (H : Large R N)
    (hw : SlowDemod.Window R v M L c N m₀) :
    Controlled R 3 (fun i => envelope R ψ N m₀ i - Ripple.ground v) := by
  have hr := (SlowDemod.deviation D hw).1
  obtain ⟨b,hb,he⟩ := D.first 0
  have hh := ((ratio D.smooth H).scale hb.le)
  have ht := (Budget.const R (show 0 ≤ |SlowDemod.coefficient| / period from
    div_nonneg (abs_nonneg _) Meridian.positive.le))
  have hq := Budget.sqrt (d := 3) ((hh.mul hh).mul' ht)
  refine ⟨hr,hq.mono (fun _ => Quartic.wave_nonneg _) ?_⟩
  filter_upwards [hr,R.down.eventually he,hw] with i hi hj hk
  refine (SlowDemod.mass_estimate hi (hj _ _ hk.1 hk.2)).trans (Real.sqrt_le_sqrt ?_)
  rw [← sq,← mul_div_assoc _ |SlowDemod.coefficient|]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _))
    Meridian.positive.le

lemma peak (hu : Bounded R U) : SlowSup.Peak R 0 U := by
  obtain ⟨C,hC,h⟩ := hu
  exact ⟨_,Budget.const R hC.le,h.mono fun _ hi => hi.2.2⟩

lemma product (hu : Slow R U) (hv : Slow R V)
    (he : Controlled R 3 (fun i => U i - V i)) (σ : Bool) :
    Controlled R 3 (fun i => U i * partner σ (U i) - V i * partner σ (V i)) := by
  have hp : Controlled R 3 (fun i => partner σ (U i) - partner σ (V i)) := by
    cases σ
    · exact he.conjugate.congr (Eventually.of_forall fun i => (star_sub ..).symm)
    · exact he
  have hq := partner_slow hv σ
  have ha := hp.mul hu.rapid (peak hu.base) (d := 3)
  have hb := he.mul hq.rapid (peak hq.base) (d := 3)
  refine (ha.add hb).congr (Eventually.of_forall fun i => ?_)
  ring

lemma main (v : Normal) (M : Cylinder) (σ : Bool) :
    Carrier.base M (Ripple.ground v * partner σ (Ripple.ground v)) = leading v M := by
  funext z x
  change Carrier.weight M x * ((v.φ z:ℂ) * partner σ (Ripple.ground v) z x) =
    ((v.φ z ^ 2:ℝ):ℂ) * Carrier.weight M x
  cases σ <;> simp [partner,Ripple.ground,Envelope.toWave,Envelope.row] <;> ring

lemma replace (hm : ModelSmooth M) (hv : Calibrated v) (hu : Slow R U)
    (he : Controlled R 3 (fun i => U i - Ripple.ground v)) (σ : Bool) :
    Controlled R 3 (fun i => forcing σ M R U i - leading v M) := by
  have hg := (SlowDemod.constant R (Ripple.ground_ok hv)).slow
  have ht := SlowSource.mult hm (product hu hg he σ)
  have hk := SlowDemod.bounded (hg.mul (partner_slow hg σ)).base
  have hl := SlowSource.mult_error hm hk
  refine (ht.add (hl.lower (by decide))).congr (Eventually.of_forall fun i => ?_)
  rw [forcing,SlowSource.rhs_eq,← main v M σ]
  funext z x
  simp only [Pi.add_apply,Pi.sub_apply,Carrier.mult]
  ring

lemma spin_sub (z : ℤ) (f g : Wave) : spin z f - spin z g = spin z (f-g) := by
  funext r x
  simp only [spin,Pi.sub_apply,mul_sub]

lemma model (D : Setting v S M L ψ) (h : ModeGap.Along R L N m₀) (σ : Bool) :
    Model R v M (carrier σ N) (forcing σ M R (SlowDemod.wave R ψ N m₀)) := by
  obtain ⟨c,C,H⟩ := SlowDemod.family D.cal D.smooth D.torus D.waves
  have hw := ModeGap.window D h H.pos
  have ht := replace D.smooth D.cal (SlowDemod.slow H hw) (small H (ModeGap.high D h) hw) σ
  refine ⟨centered H hw σ,?_,ht.norm.congr ?_⟩
  · filter_upwards [ht.rapid] with i hi
    rw [derived,spin_sub]
    exact spin_rapid hi _
  filter_upwards with i
  rw [derived,spin_sub,spin_norm]

end Corner.ModeProduct
