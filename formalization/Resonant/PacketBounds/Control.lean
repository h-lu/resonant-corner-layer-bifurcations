module
public import Resonant.PacketBounds.Family

@[expose] public noncomputable section
namespace Corner.PacketBounds
open Set Filter Topology MeasureTheory Meridian Away ModelTail
open scoped Classical ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {r k n N : ℕ} {v : Normal} {M : Fin r → Cylinder} {h a b t l s c C : ℝ}
  {A : Set ℝ} {e : Fin k → Packet r} {u w y z : Packet r} {x : Corner.E k}
  {S : Scale} {P : Packets.System v M h} {j : Fin r} {m : ℤ}
  {f g : Wave} {ι κ : Type} {R : Regime ι} {T : Regime κ} {σ : κ → ι}
  {U W Y : ι → Packet r} {B K : ι → ℝ} {F G : ι → Wave}
open Packets
open RankOne
open GraphBounds
variable {Λ : ι → ℝ} {E₀ : ι → Fin k → Packet r} {X : ι → Corner.E k}


structure Control (v : Normal) (M : Fin r → Cylinder) (S : Scale) : Prop where
  calibrated : Calibrated v
  models : ∀ j, ModelSmooth (M j)
  scale : S.L.potential = v.lower
  small : ∀ j, FlatForm.Small S (M j)
  coefficients : ∀ {ι : Type} (R : Regime ι) (j), GraphBounds.Coefficients R S (M j)

lemma Control.ranges (H : Control v M S) (R : Regime ι) :
    ∀ᶠ i in R.l, ∀ j, RangeAt v (M j) S (R.h i) :=
  eventually_all.mpr fun j => R.down.eventually (rangeAt (H.models j) H.scale (H.small j))

lemma Control.systems (H : Control v M S) (R : Regime ι) :
    ∀ᶠ i in R.l, Nonempty (Packets.System v M (R.h i)) :=
  (H.ranges R).mono fun _ hi => ⟨S,H.scale,fun j => (hi j).valid⟩

theorem Control.residual (H : Control v M S) (hu : ∀ᶠ i in R.l, RealPacket M (U i))
    (hy : Tame R M Y) (he : ∀ᶠ i in R.l, PacketGap.Residual v M (R.h i) (B i) (U i) (Y i))
    (ha : 0 ≤ a) (hb : ∀ᶠ i in R.l, |B i| ≤ a)
    (hx : Cost R false (fun i => packetPair (U i) (U i))) :
    Tame R M U := by
  obtain ⟨c,hc,hw⟩ := hy.bound
  let C := max (a+|S.d|+1) c
  have hd : ∀ᶠ i in R.l, Bounded (R.h i) C (U i) := by
    filter_upwards [H.ranges R,H.systems R,hu,hy.real,he,hb,hw] with i hi ⟨P⟩ hj hk ht hl hm
    exact supported P hj hk ht hi ((le_abs_self _).trans hl) (le_max_left ..) (hm.mono (le_max_right ..))
  refine ⟨hu,⟨C,hc.trans (le_max_right ..),hd⟩,fun j => ?_⟩
  let F := fun p : ι × ℤ => clipped (R.h p.1) C (B p.1) p.2
  refine ModelTail.solve (B := F) H.calibrated (H.models j) (H.coefficients (degrees R) j)
    (add_nonneg ha (sq_nonneg C)) ?_ ?_ ?_ ?_ (hy.localize j)
  · apply degrees_iff.mpr
    filter_upwards [R.pos,hb] with i hi hj m
    exact clipped_le hi.le hj C _
  · exact (first R).eventually ((H.ranges R).mono fun _ hi => hi j)
  · apply degrees_iff.mpr
    filter_upwards [H.systems R,hu,hy.real,he,hd] with i ⟨P⟩ hi hj hh hk m
    exact clipped_solves P hi hj hh hk j m
  have hh : Growth R (fun i => ‖packetPair (U i) (U i)‖) := hx
  apply grow_le (grow_pull (T := degrees R) (hh.add (Variation.Growth.const zero_le_one) R.scale)
    (first R) (fun _ => rfl)) (Eventually.of_forall fun _ => Quartic.wave_nonneg _)
  apply degrees_iff.mpr
  filter_upwards [hu] with i hi m
  have ht := (mass_le S hi j m).trans (Real.le_norm_self _)
  change waveNorm (U i j m) ≤ ‖packetPair (U i) (U i)‖ + 1
  nlinarith only [ht,sq_nonneg (waveNorm (U i j m)-1)]

theorem Control.mode (H : Control v M S) (hu : ∀ᶠ i in R.l, MMode v M (R.h i) (B i) (U i))
    (ha : 0 ≤ a) (hb : ∀ᶠ i in R.l, |B i| ≤ a) : Tame R M U :=
  H.residual (hu.mono fun _ hi => hi.1) (Tame.zero R M)
    (hu.mono fun _ hi => homogeneous hi) ha hb
    ((Cost.const R (1:ℝ)).congr (hu.mono fun _ hi => hi.2.1))

end Corner.PacketBounds
