module
public import Resonant.Curve.Surface

@[expose] public noncomputable section
namespace Corner.Curve
open Set Filter Topology Metric MeasureTheory TopologicalSpace Physical Outside
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 500000
variable {d : Data 2} {D : Set (E 2)} {T : Collar d}
  {x y w e : E 2} {f : Field 2} {g u : ℝ → E 2} {F : E 2 → E 2}
  {a b c r s t h ρ z : ℝ} {v : Normal}


lemma chart_open (hd : Geometry d) (H : Along T F) (hg : Stream.Path F g)
    (hx : g 0 ∈ d.surface) :
    map (chart d g) (𝓝 0) = 𝓝 (g 0) := by
  have hc := chart_smooth hd H hg hx
  have ht := hc.hasStrictFDerivAt (hc.differentiableAt (by simp)).hasFDerivAt (by simp)
  conv_rhs => rw [← chart_zero d g]
  apply ht.map_nhds_eq_of_surj
  apply LinearMap.range_eq_top.mpr
  have he : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ (E 2) := by
    simp [Module.finrank_prod,E]
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro p hp
  exact independent hd hx p ((chart_deriv hd H hg hx p).symm.trans hp)

lemma short (hd : Geometry d) (H : Along T F) (hg : Stream.Path F g)
    (hx : g 0 ∈ d.surface) :
    ∀ᶠ y in 𝓝 (g 0), y ∈ d.surface → ∃ t : ℝ, |t| < 1 ∧ g t = y := by
  rw [← chart_open hd H hg hx,eventually_map]
  have ht : ∀ᶠ p : ℝ × ℝ in 𝓝 0, |p.1| < 1 :=
    continuousAt_fst.abs.eventually (gt_mem_nhds (by simp))
  have hr : ∀ᶠ p : ℝ × ℝ in 𝓝 0, |p.2| < T.R :=
    continuousAt_snd.abs.eventually (gt_mem_nhds (by simpa using T.pos hd))
  filter_upwards [ht,hr] with p hp hq hy
  have hb := (T.inverse _ (H.surface hd hg hx (mem_range_self p.1)) p.2 hq).1
  have he : p.2 = 0 := hb.symm.trans (T.base hd hy).1
  exact ⟨p.1,hp,by simp [chart,he,Data.atR]⟩

theorem Along.regular (hd : Geometry d) (hD : Label d D) (H : Along T F) :
    Stream.Regular F D := by
  refine ⟨H.ready,fun _ hg hx => H.fixed hd hD hg hx,?_,?_⟩
  · intro g hg hx
    rw [eventually_nhdsWithin_iff]
    exact (short hd H hg (hD.1 hx)).mono fun y hy hh => hy (hD.1 hh)
  intro x hx
  rw [H.agrees _ (hD.1 hx)]
  exact moving hd (hD.1 hx)


end Corner.Curve
