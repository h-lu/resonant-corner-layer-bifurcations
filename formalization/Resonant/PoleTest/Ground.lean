module
public import Resonant.PoleOrder.Equivalent

@[expose] public noncomputable section
namespace Corner.PoleTest
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000


variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g f₁ f₂ g₁ g₂ : Wave} {a b x y z h c r s t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
  {K : Set ℝ} {U : ℝ → Levels} {σ τ : Bool} {l k d q : ℕ}
  {S : Meridian.Scale}
variable {E : ℕ → ℕ → Set ℝ} {F : Set ℝ}
open ShapeStrip (Block)
open Away (Regime)
variable {P : Revolution} {G : Block v P} {ι : Type} {R : Regime ι} {N D : ι → ℕ}
  {X Y T : ι → ℝ}
open PoleCount (Double Point Local)
variable {X₁ X₂ : ι → ℝ}
variable (H₀ : Double G K x R N D s σ Y T)
open Meridian Strip
open Rayleigh (energy)
open ModeCut (normE normE_sq mass_le)
open GroundBand (angularEnergy bounded_kinetic mass_weight)
open PolePath
variable {p : Plane} {u w e : graph S.A} {D₀ : ι → ℕ} {μ γ : ℝ}
variable (hs : S.L.potential = v.lower)
open ModeLocal (place Equation represented)
open ModeProduct (solve moment)
open PoleGap (Wide degree)
open PoleSource (force Sources)
open Quartic (Gap)
open PoleForm (changeOp Coercive cost cost_pos Difference)
variable {Q : Op S} {M' : Cylinder} {u₁ u₂ : graph S.A}
variable {κ ν : Bool}
variable {V W U₀ U₁ U₂ : ι → ℝ} {E₀ : ι → ℝ} {Z : ι → graph S.A}
open PoleInverse (Solution vector amount energyLimit)
open PoleForm (main)
open PoleOrder (Bounded slopes leading)
open SlowSup (Controlled Estimates)
open ModeGap (Setting Track ScaleLimit)
open ModeLocal (Gaps Inverse)
open ModeSource (spin spin_rapid)
variable {U₀' W' : ι → Wave} {Z₀ : ι → ℤ}

def test (v : Normal) (M : Cylinder) := tensor v.φ (Carrier.weight M)

lemma radial (hv : Calibrated v) : Carrier.Radial v.φ :=
  ⟨hv.smooth,axial_rapid hv.smooth hv.tail⟩

lemma rapid (hv : Calibrated v) (hm : ModelSmooth M) : rapidWave (test v M) :=
  Carrier.tensor_ok (radial hv) (Carrier.nzero hm)

lemma axial (hv : Calibrated v) (M : Cylinder) :
    ModeTrial.Axial v (1*v.a) 0 (test v M) := by
  have he (z : ℝ) : Corner.A v.lower v.φ z + (1*v.a)*v.φ z = (0 : Line) z := by
    rw [hv.mode.2.2.2 z,Pi.zero_apply]
    ring
  have hu := ModeTrial.radial (radial hv) M he
  rwa [show tensor 0 (Carrier.weight M) = 0 by
    funext z w; simp [tensor,Meridian.axial]] at hu

lemma projection (hv : Calibrated v) (hm : ModelSmooth M) :
    bracket (ModeProduct.leading v M) (test v M) ≠ 0 := by
  have he (x : ℝ) : ‖Carrier.weight M x‖^2 = Nzero M x ^ 2 := by
    rw [Carrier.weight,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [ModeProduct.leading,test,Carrier.separated,Carrier.self he]
  have hp : (fun z => Carrier.forcingLine v z * v.φ z) = (fun z => v.φ z ^ 3) := by
    funext z; unfold Carrier.forcingLine; ring
  rw [hp]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Cubic.q_pos hv).ne')
    (Complex.ofReal_ne_zero.mpr (Quartic.average_positive hm).ne')

lemma spin_zero (z : ℤ) : spin z 0 = 0 := by funext u w; simp [spin]

theorem incompatible [R.l.NeBot] (E : Estimates v S M) (hl : ScaleLimit R v M D₀ Z₀ 1)
    (hm : ModeProduct.Model R v M Z₀ U₀') (hi : Inverse R v M D₀ U₀' W')
    (hw : Controlled R 0 W') : False := by
  have hg := rapid E.cal E.smooth
  have hf : rapidWave (ModeProduct.leading v M) :=
    Carrier.tensor_ok (Carrier.source_rapid E.cal) (Carrier.nzero E.smooth)
  have ht := ModeTrial.limit E hl (axial E.cal M) zero_rapid hg hm.center.control hw hi
  have hd := ModeTrial.vanishing (hm.error.pair (ModeTrial.shifted R Z₀ hg) (d := 3))
  have hb := ht.sub hd
  rw [sub_zero] at hb
  have he : Tendsto (fun _ : ι => bracket (ModeProduct.leading v M) (test v M)) R.l (𝓝 0) := by
    refine hb.congr' ?_
    filter_upwards [hm.center.control.rapid,hw.rapid] with i h₁ h₂
    rw [spin_zero,Quartic.bracket_zero h₂,sub_zero,
      SlowTrial.first_difference h₁ (spin_rapid hf _) (spin_rapid hg _),
      sub_sub_cancel,ModeTrial.spin_pair]
  exact projection E.cal E.smooth (tendsto_nhds_unique tendsto_const_nhds he)

end Corner.PoleTest
