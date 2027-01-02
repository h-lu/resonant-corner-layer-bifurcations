module
public import Resonant.ShapeWindow.Torus
public import Resonant.OpTime.Levels
public import Resonant.TorusJet.Odd

@[expose] public noncomputable section
namespace Corner.ShapeStrip
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}

structure Block (v : Normal) (P : Revolution) where
  cal : Calibrated v
  family : TorusFamily P
  K : Set ℝ
  compact : IsCompact K
  inside : K ⊆ P.I
  profile : ℕ → ShapeODE.Profile
  profiles : ShapeDefect.Profiles v P profile
  θ : Line
  α : ℕ → ℝ
  choice : ShapeTail.Selection P K profile θ α

theorem prepare (hv : Calibrated v) (hf : TorusFamily P) (hk : K ⊆ P.I) (hc : IsCompact K) :
    ∃ B : Block v P, K ⊆ interior B.K := by
  obtain ⟨I,hI,hk',hi⟩ := exists_compact_between hc hf.1 hk
  obtain ⟨A,ha⟩ := ShapeDefect.profiles hv hf
  obtain ⟨θ,α,h₀⟩ := ShapeTail.select ha hf hi hI
  exact ⟨⟨hv,hf,I,hI,hi,A,ha,θ,α,h₀⟩,hk'⟩

namespace Block
variable (B : Block v P)

def Y := ShapeSum.model P B.profile B.θ B.α

lemma chosen (hk : K ⊆ B.K) : ShapeCut.Chosen P K B.profile B.θ B.α :=
  ⟨B.choice.cut,B.choice.down,B.choice.anti,fun j ρ hr => B.choice.small j ρ (hk hr)⟩

lemma sum (hk : K ⊆ B.K) (hc : IsCompact K) : InnerSum v P K B.Y :=
  ShapeSum.summed (B.chosen hk) B.profiles B.family (hk.trans B.inside) hc

lemma torus (hr : ρ ∈ B.K) : TorusModel v P ρ (B.Y ρ) :=
  ShapeWindow.torus_model B.cal B.profiles B.family B.inside B.choice hr

lemma smooth (hr : ρ ∈ P.I) : ModelSmooth (B.Y ρ) :=
  ShapeSum.smooth B.choice.toChosen B.profiles B.family hr

lemma beta (hr : ρ ∈ B.K) : betaZero v (B.Y ρ) = 0 :=
  TorusJet.beta B.cal B.family B.inside (B.sum Subset.rfl B.compact) hr (B.torus hr).1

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

end Block

end Corner.ShapeStrip
