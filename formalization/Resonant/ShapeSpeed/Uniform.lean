module
public import Resonant.ShapeSpeed.Rates

@[expose] public noncomputable section
namespace Corner.ShapeSpeed
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}
open ShapeStrip GroundBand Rayleigh
variable {B : Block v P} {u : graph S.A} {σ τ : Bool} {γ D : ℝ}

def majorant (v : Normal) (S : Scale) (γ C D : ℝ) :=
  max 1 (max (cost v S γ C D) (coefficient S γ C))

lemma below (v : Normal) (S : Scale) (γ C D : ℝ) :
    cost v S γ C D ≤ majorant v S γ C D := (le_max_left ..).trans (le_max_right ..)

structure Uniform (B : Block v P) (K : Set ℝ) (S : Scale) (γ C D ε : ℝ) : Prop where
  compact : IsCompact K
  inside : K ⊆ interior B.K
  interval : B.Interval ε
  point : ∀ ρ ∈ K, ∀ h ∈ Ioo 0 ε, Control B S (ρ,h) γ C D

namespace Uniform
variable (H : Uniform B K S γ C D ε)
include H

lemma lip (n m : ℕ) (τ : Bool) :
    LocallyLipschitzOn (K ×ˢ Ioo 0 ε) (fun q => B.levels q.1 q.2 n m τ) :=
  (H.interval.lip n m τ).mono (Set.prod_mono_left H.inside)

lemma level (hc : c ≤ γ/8) (hr : ρ ∈ K) (hh : h ∈ Ioo 0 ε)
    (hn : NearEnergy v (B.Y ρ) (B.levels ρ) c h n m) (τ : Bool) :
    |B.levels ρ h n m τ - waveCompare v (B.Y ρ) h n m| ≤ majorant v S γ C D*h^2 := by
  have he := H.point _ hr _ hh
  exact (GroundBand.close he.toComparison he.ordered (B.beta he.inside) hc hn τ).trans
    (mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_right ..)) (sq_nonneg _))

theorem time (hc : c ≤ γ/8) (hr : ρ ∈ K) :
    ∀ᵐ h ∂volume.restrict (Ioo 0 ε), ∀ n m, NearEnergy v (B.Y ρ) (B.levels ρ) c h n m →
      ∀ τ, WaveSpeed (B.Y ρ) (B.levels ρ) h (majorant v S γ C D) n m τ := by
  filter_upwards [H.interval.ae_time (H.inside hr),ae_restrict_mem measurableSet_Ioo] with h hd hh
  intro n m hn τ
  have he := (H.point _ hr _ hh).time hc hn (hd n m τ)
  exact ⟨he.1,he.2.trans (mul_le_mul_of_nonneg_right (below ..) (sq_nonneg _))⟩

theorem shape (hc : c ≤ γ/8) (hh : h ∈ Ioo 0 ε) :
    ∀ᵐ ρ ∂volume.restrict K, ∀ n m, NearEnergy v (B.Y ρ) (B.levels ρ) c h n m →
      ∀ τ, DifferentiableAt ℝ (fun r => B.levels r h n m τ) ρ ∧
        |logD 1 (fun r => B.levels r h n m τ) ρ - 2*(meridianK (B.Y ρ) h n)^2| ≤
          majorant v S γ C D*h^2 := by
  filter_upwards [H.interval.ae_shape H.inside hh,ae_restrict_mem H.compact.measurableSet] with ρ hd hr
  intro n m hn τ
  exact ⟨hd n m τ,((H.point _ hr _ hh).shape hc hn (hd n m τ)).trans
    (mul_le_mul_of_nonneg_right (below ..) (sq_nonneg _))⟩

end Uniform

end Corner.ShapeSpeed
