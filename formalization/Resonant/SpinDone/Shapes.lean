module
public import Resonant.SpinSource.Close
public import Resonant.PoleTest.Exclude
public import Resonant.SpinIndex.Reduction

@[expose] public noncomputable section
namespace Corner.SpinDone
open Set Filter Topology MeasureTheory
open scoped Classical ContDiff
set_option autoImplicit false
set_option maxHeartbeats 470000
open ShapeStrip (Block)
open ShapeFrame (waves)
open SpinIndex (Ready)
variable {v : Normal} {P : Revolution} {G : Block v P} {x : ℝ} {K : Set ℝ}

theorem point (hx : x ∈ interior G.K) (hd : SeparateDegrees v (G.Y x))
    (hi : Interaction v (G.Y x) (G.levels x) (waves G x)) : Ready v P x := by
  have hm := G.torus (interior_subset hx)
  have hw := ShapeExpansion.waves hx
  obtain ⟨S,H⟩ := SlowWindow.estimates hx
  have hp := SlowSign.positive H hm.2.1 hw (SlowWindow.zero H hm.2.1 hw)
  exact ⟨G.inside (interior_subset hx),G.Y x,G.levels x,waves G x,hm,hw,fun _ => hd,
    SpinZero.enough G.cal hm.1 hm.2.1 hw hd (ShapeExpansion.one hx) hp (SpinSource.high hx hd hi)⟩

theorem patch (hv : Calibrated v) (hf : TorusFamily P) (hi : ShapeInterval P.I K) :
    ∀ᵐ x ∂volume, x ∈ K → Ready v P x := by
  obtain ⟨G,hk⟩ := ShapeStrip.prepare hv hf hi.1 (ShapeExpansion.interval_compact hi)
  filter_upwards [ShapeExpansion.separated hi hk,
    PoleCount.interactions hi hk (PoleTest.excluded G K)] with x hd hh hx
  exact point (hk hx) (hd hx) (hh hx (hd hx))

theorem full (hv : Calibrated v) (hf : TorusFamily P) :
    Full P.I {x | Ready v P x} := by
  obtain ⟨K,hi,hk⟩ := Shapes.intervals hf.1 hf.2.1.nonempty
  have he : ∀ᵐ x ∂volume, ∀ i, x ∈ K i → Ready v P x :=
    ae_all_iff.mpr (fun i => patch hv hf (hi i))
  refine ⟨fun _ hx => hx.1,?_⟩
  apply measure_mono_null _ (ae_iff.mp he)
  rintro x ⟨hx,hd⟩ he'
  rw [← hk] at hx
  obtain ⟨i,hm⟩ := mem_iUnion.mp hx
  exact hd (he' i (interior_subset hm))

theorem results (hv : Calibrated v) : TorusTheorems v :=
  SpinIndex.complete hv (fun _ hf => full hv hf)

end Corner.SpinDone
