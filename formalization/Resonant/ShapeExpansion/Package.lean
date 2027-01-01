module
public import Resonant.ShapeExpansion.Bounds
public import Resonant.ShapePair.Trace
public import Resonant.Carrier.Models

@[expose] public noncomputable section
namespace Corner.ShapeExpansion
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open ShapeStrip Away Mixed JetPull ShapeZone
open ShapeBox (Hub)
open ShapeCount (Ready)
open WaveBounds (orders eventually_orders)
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {S : Scale}
  {a b h t x z r s c C ρ ε δ κ η α γ D : ℝ} {l m n j i : ℕ}
  {B : Block v P} {ι : Type} {R : Regime ι} {d : ι → ℝ} {N M : ι → ℕ}
  {Z : ShapePencil.Entries} {U : ShapeAmp.Terms} {E : ShapeAmp.Energy}
  {w : ι → Hub} {w₀ : ℕ × ι → Hub} {b₀ : Bool}
open ShapeOrbit (observe)
open ShapeRead (Estimate)
open ShapeTruncate (remainder)
variable {k J : ℕ}

lemma interval_compact (hi : ShapeInterval P.I K) : IsCompact K := by
  obtain ⟨_,_,_,_,rfl⟩ := hi
  exact isCompact_Icc

lemma waves (hr : ρ ∈ interior B.K) :
    Waves v (B.Y ρ) (B.levels ρ) (ShapeFrame.waves B ρ) :=
  ShapeGraph.waves (bounds B) (expansion B) hr (B.beta (interior_subset hr))

lemma shape (hk : K ⊆ interior B.K) :
    ShapeBounds v K B.Y B.levels (ShapeFrame.waves B) :=
  fun _ hc hi => bounds B _ hc (hi.trans hk)

lemma series (hk : K ⊆ interior B.K) :
    TorusExpansion v K B.Y B.levels (ShapeFrame.waves B) :=
  fun _ hc hi => expansion B _ hc (hi.trans hk)

lemma trace (hi : ShapeInterval P.I K) (hk : K ⊆ interior B.K) :
    ShapeGraph.HighTrace K B.levels := by
  obtain ⟨_,_,_,_,h⟩ := ShapeCount.levels hk (interval_compact hi)
  exact ShapePair.high_trace h

theorem centers (hi : ShapeInterval P.I K) (hk : K ⊆ interior B.K) :
    ShapeCenters v K B.levels :=
  ShapeGraph.centers B.cal hi (fun _ hr => B.torus (interior_subset (hk hr)))
    (fun _ hr => B.beta (interior_subset (hk hr))) (shape hk) (trace hi hk)

theorem separated (hi : ShapeInterval P.I K) (hk : K ⊆ interior B.K) :
    ∀ᵐ ρ ∂volume, ρ ∈ K → SeparateDegrees v (B.Y ρ) :=
  InverseSquare.separate B.cal hi (fun _ hr =>
    ⟨B.torus (interior_subset (hk hr)),waves (hk hr)⟩) (centers hi hk)

theorem one (hr : ρ ∈ interior B.K) :
    OnePair v (B.Y ρ) (B.levels ρ) (ShapeFrame.waves B ρ) :=
  Carrier.torus_pair B.cal (B.torus (interior_subset hr)).1
    (B.sum (Subset.refl _) B.compact) (interior_subset hr) (waves hr)

theorem analysis (hv : Calibrated v) (hf : TorusFamily P)
    (hl : ∀ (B : Block v P) ρ, ρ ∈ interior B.K →
      SeparateDegrees v (B.Y ρ) → LowMeridian v (B.Y ρ) (B.levels ρ))
    (hg : ∀ (B : Block v P) K, ShapeInterval P.I K → K ⊆ interior B.K →
      ∀ᵐ ρ ∂volume, ρ ∈ K → SeparateDegrees v (B.Y ρ) →
        Interaction v (B.Y ρ) (B.levels ρ) (ShapeFrame.waves B ρ)) :
    TorusAnalysis v P := by
  apply Carrier.analysis hv hf
  intro K hi
  obtain ⟨B,hk⟩ := prepare hv hf hi.1 (interval_compact hi)
  have hs := hk.trans interior_subset
  exact ⟨B.Y,B.levels,ShapeFrame.waves B,B.sum hs (interval_compact hi),
    fun _ hr => B.torus (hs hr),shape hk,series hk,trace hi hk,
    fun _ hr => hl B _ (hk hr),hg B K hi hk⟩

end Corner.ShapeExpansion
