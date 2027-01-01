module
public import Resonant.MeanZoom.CloseSign

@[expose] public noncomputable section
namespace Corner.MeanZoom
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped ContDiff RealInnerProductSpace NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Up Outside Zoom
variable {N n j k : ℕ} {d : Data N} {S : Set (Field N)} {D : Set (E N)}
  {x y e : E N} {f g u p : Field N} {s r₀ t ε : ℝ}
  {ι : Type} {l : Filter ι} {U : Ultrafilter ι} {A P Q : ι → Field N}
  {b a : ι → E N} {r h c : ι → ℝ} {B θ κ C ρ : ℝ} {M : ℕ} {v : Normal}
  {R : Refs N} {W : Jets N} {Y : Directions N}


lemma Sheet.converse_single (J : Sheet v d S D R) (hv : Calibrated v) (ho : Orders M θ) :
    ∀ᶠ B in atTop, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ p ∈ S, ∀ u, Solves (d.mean p) t u →
      SupLE d (u - baseR d D R p t) (t^(1+m₀ M θ)) → Layer (d.mean p) D B M θ t u := by
  filter_upwards [J.strip_bounds hv ho,eventually_gt_atTop 0] with B hb hp
  filter_upwards [hb,J.outer_bound (m_pos ho),J.close_sign hv (m_pos ho)]
    with t ht hq hs p hpi f hf hc
  exact ⟨J.label,⟨hf,hp,ho,ht p hpi f hf hc,hq p hpi f hc⟩,hs p hpi f hc⟩

theorem Collection.recovery (T : Collection v d S R) (hv : Calibrated v) :
    UniformRecovery (data d S) R := by
  intro M θ ho
  refine ⟨fun B _ => T.automatic hv B ho,?_⟩
  let L := {D : Set (E N) // Label d D}
  let : Finite L := (labels_finite T.base).to_subtype
  have ht := eventually_all.mpr fun D : L => Sheet.converse_single ⟨T,D.2⟩ hv ho
  filter_upwards [ht] with B hb
  refine ⟨1,one_pos,?_⟩
  filter_upwards [eventually_all.mpr hb] with t ht
  rintro _ ⟨p,hp,rfl⟩ D hD f hf hc
  rw [one_mul] at hc
  exact ht ⟨D,hD⟩ p hp f hf hc


end Corner.MeanZoom
