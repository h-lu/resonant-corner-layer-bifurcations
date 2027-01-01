module
public import Resonant.Ripple.UniformPair
public import Resonant.Azimuth.Spectrum
public import Resonant.Band.Plane

@[expose] public noncomputable section
namespace Corner.Ripple
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {M : Cylinder} {v : Normal} {L : Levels}
  {u w f g : Wave} {y y' : H} {r s : graph S.A} {a h t b c C : ℝ}
  {i j : Axis} {p : Plane} {z x : ℝ} {G : Axis → Wave} {α β : ℂ}
open Carrier
variable {ι : Type} {F G₀ : ι → Wave} {d e : ι → ℂ} {l : ℝ → ℂ}
variable {q : Window v M} {U V : ℝ → Line} {m : ℕ}
open Envelope
variable {A₀ B₀ : Window v M → Wave}
variable {d₀ : Data 2} {D : Set (Corner.E 2)}


theorem plane_uniform (hv : Calibrated v) (hd : Geometry d₀) (hD : Label d₀ D)
    (hm : PlaneModel v d₀ D M) (hs : S.L.potential = v.lower) :
    Duo.Uniform v M S :=
  uniform hv hm.1 hs (first_symbol hv hd hD hm) (Shear.entries hv hd hD hm hs)

theorem law (hv : Calibrated v) (hd : Geometry d₀) (hD : Label d₀ D)
    (hm : PlaneModel v d₀ D M) (hl : Enumerates v M L) :
    ∃ c > 0, ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), LevelLaw v M L c C h := by
  obtain ⟨S,hs⟩ := Meridian.scale hv.lower
  exact (plane_uniform hv hd hD hm hs).law hv hm.1 hm.2.1 hl (Band.plane hv hd hD hm) hs

theorem levels (hv : Calibrated v) (hd : Geometry d₀) (hD : Label d₀ D) (hcon : IsConnected D) :
    ∃ M L, PlaneModel v d₀ D M ∧ Enumerates v M L ∧
      ∃ c > 0, ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), LevelLaw v M L c C h := by
  obtain ⟨M,hm⟩ := Curve.model hv hd hD hcon
  obtain ⟨L,hl⟩ := Azimuth.exists_levels hv hm.1
  exact ⟨M,L,hm,hl,law hv hd hD hm hl⟩


end Corner.Ripple
