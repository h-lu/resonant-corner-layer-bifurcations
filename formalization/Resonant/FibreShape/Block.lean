module
public import Resonant.FibreShape.Tail
public import Resonant.ShapeStrip.Block
public import Resonant.Band.Torus
public import Resonant.TubeChart.Axial

@[expose] public noncomputable section
namespace Corner
open Set Filter Topology MeasureTheory
open scoped ContDiff Classical RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
def AxialTorusModel (v : Normal) (f : Revolution) (ρ : ℝ) (M : Cylinder) :=
  ModelSmooth M ∧ M.toroidal = true ∧ M.ρ = ρ ∧
  (∀ x, M.a x = M.γ x 0) ∧
  (∃ y : Line, ContDiff ℝ ∞ y ∧ (∀ x, 0 < deriv y x ∧ y (x+period) = y x + period) ∧
    M.γ = f.γ ρ ∘ y ∧ M.n = f.normal ρ ∘ y) ∧ Band.Tube v M

namespace ShapeStrip
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}

structure AxialBlock (v : Normal) (P : Revolution) where
  cal : Calibrated v
  family : TorusFamily P
  K : Set ℝ
  compact : IsCompact K
  inside : K ⊆ P.I
  profile : ℕ → ShapeODE.Profile
  profiles : ShapeDefect.AxialProfiles v P profile
  θ : Line
  α : ℕ → ℝ
  choice : ShapeTail.Selection P K profile θ α

namespace AxialBlock
variable (B : AxialBlock v P)

def Y := ShapeSum.model P B.profile B.θ B.α

lemma chosen (hk : K ⊆ B.K) : ShapeCut.Chosen P K B.profile B.θ B.α :=
  ⟨B.choice.cut,B.choice.down,B.choice.anti,fun j ρ hr => B.choice.small j ρ (hk hr)⟩


lemma smooth (hr : ρ ∈ P.I) : ModelSmooth (B.Y ρ) :=
  ShapeSum.axial_smooth B.choice.toChosen B.profiles B.family hr

lemma odd_first (hr : ρ ∈ P.I) (x : ℝ) : Function.Odd (fun z => (B.Y ρ).first z x) := by
  intro z
  change B.profile 1 (ρ,x) (ShapeAngle.radius P ρ x * (-z)) = - B.profile 1 (ρ,x) _
  rw [mul_neg,B.profiles.odd ρ hr x]
  rfl

lemma beta (hr : ρ ∈ B.K) : betaZero v (B.Y ρ) = 0 :=
  TorusJet.vanishes B.cal (B.odd_first (B.inside hr))

def levels (ρ : ℝ) : Levels := fun h =>
  if hd : Valid (B.Y ρ) h then (Azimuth.spectrum B.cal hd).some.label else 0

lemma exact_levels (hd : Valid (B.Y ρ) h) : Azimuth.Exact v (B.Y ρ) (B.levels ρ) h := by
  have he (n m : ℕ) (s : Bool) :
      B.levels ρ h n m s = (Azimuth.spectrum B.cal hd).some.label n m s := by
    simp [levels,hd]
  constructor
  · intro n m s
    rw [he]
    exact Azimuth.Spectrum.labels ..
  · intro n m l s
    rw [he,he,Azimuth.Spectrum.label,Azimuth.Spectrum.label]
    ring
  intro m a u hu
  obtain ⟨k,hk⟩ := (Azimuth.spectrum B.cal hd).some.covers _ _ _ hu
  obtain ⟨n,s,hn⟩ := Azimuth.occurrence k
  exact ⟨n,s,by rw [he,Azimuth.Spectrum.label,hn,Nat.add_sub_cancel,hk]⟩

end AxialBlock


end ShapeStrip

end Corner
