module
public import Resonant.ShapePotential.Correction

@[expose] public noncomputable section
namespace Corner.ShapePotential
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}
open ShapeStrip ShapeOrder ShapeTaylor
open ShapeODE (Profile Sector Growing)
variable {B : Block v P} {u : graph S.A} {σ τ : Bool} {γ D : ℝ}
variable {U V W : Profile} {f g : Line} {κ : Bool} {m₀ : ℤ}
open ShapeSlide ShapeSpeed

theorem data (hk : K ⊆ interior B.K) (hc : IsCompact K) :
    ∃ (S : Scale) (γ D ε : ℝ), Rungs.Ground v S γ ∧ 0 < D ∧ Uniform B K S γ D D ε := by
  obtain ⟨S,hs⟩ := Meridian.scale B.cal.lower
  obtain ⟨γ,hg⟩ := Rungs.ground B.cal hs
  obtain ⟨D,hd,ε,hu⟩ := uniform hk hc hg
  exact ⟨S,γ,D,ε,hg,hd,hu⟩

end Corner.ShapePotential
