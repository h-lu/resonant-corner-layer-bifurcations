module
public import Resonant.Roam.CloseSign
public import Resonant.GrowthJets.Controls

@[expose] public noncomputable section
namespace Corner.Roam
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped ContDiff RealInnerProductSpace NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Up Outside Zoom
variable {N n j k : ℕ} {d : Data N} {S : Set (Data N)} {D : Set (E N)}
  {x y e : E N} {f g u p : Field N} {s r₀ t ε : ℝ}
  {ι : Type} {l : Filter ι} {U : Ultrafilter ι} {A F : ι → Field N} {P : ι → Data N}
  {Φ Ψ : ι → E N → E N} {L : ι → Set (E N)}
  {Λ : ι → Set (E N)} {b a : ι → E N} {r h c : ι → ℝ} {B θ κ C ρ : ℝ} {M : ℕ} {v : Normal}
  {R : Refs N} {Y : Directions N}


lemma Sheet.converse (J : Sheet v S R) (ho : Orders M θ) :
    ∀ᶠ B in atTop, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ d ∈ S, ∀ D, Label d D →
      ∀ u, Solves d t u → SupLE d (u - R d D t) (t^(1+m₀ M θ)) →
        Layer d D B M θ t u := by
  filter_upwards [J.strip_bounds J.book.normal ho,eventually_gt_atTop 0] with B hb hp
  filter_upwards [hb,J.outer_bound (m_pos ho),J.close_sign (m_pos ho)]
    with t ht hq hs d hd D hD f hf hc
  exact ⟨hD,⟨hf,hp,ho,ht _ hd _ hD f hf hc,hq _ hd _ hD f hc⟩,hs _ hd _ hD f hc⟩

theorem recovery (H : Mobile.Sheet v S R) : UniformRecovery S R := by
  let J : Sheet v S R := ⟨H⟩
  intro M θ ho
  refine ⟨fun B _ => J.automatic B ho,?_⟩
  filter_upwards [J.converse ho] with B hb
  refine ⟨1,one_pos,?_⟩
  filter_upwards [hb] with t ht d hd D hD f hf hc
  rw [one_mul] at hc
  exact ht _ hd _ hD f hf hc

def Construct (v : Normal) (S : Set (Data N)) (Y : Directions N) :=
  ∃ R W χ χb b, ReferenceBounds v S Y R W χ χb b

theorem compact_iff (hs : SmoothCompactData S) (hv : Calibrated v) :
    CompactReferences v S Y ↔ Construct v S Y := by
  constructor
  · rintro ⟨R,W,χ,χb,b,h,_⟩
    exact ⟨R,W,χ,χb,b,h⟩
  rintro ⟨R,W,χ,χb,b,h⟩
  let H : Mobile.Sheet v S R := ⟨hs,hv,Y,W,χ,χb,b,h⟩
  exact ⟨R,W,χ,χb,b,h,recovery H,GrowthJets.locality H H⟩

end Corner.Roam
