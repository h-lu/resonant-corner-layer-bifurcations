module
public import Resonant.ShapeStrip.Lipschitz
public import TauCeti.Analysis.Calculus.Rademacher

@[expose] public noncomputable section
namespace Corner.ShapeStrip
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}
variable {B : Block v P}

namespace Block.Interval
variable (J : B.Interval ε)
include J

lemma vertical (hr : ρ ∈ interior B.K) :
    OpTime.Interval v (B.Y ρ) (B.levels ρ) ε :=
  ⟨fun _ hh => (J.regular _ hr _ hh).toRegular,fun h hh =>
    J.ordered (q := (ρ,h)) ⟨hr,hh⟩⟩

lemma ae_time (hr : ρ ∈ interior B.K) :
    ∀ᵐ h ∂volume.restrict (Ioo 0 ε), ∀ n m s,
      DifferentiableAt ℝ (fun a => B.levels ρ a n m s) h :=
  (J.vertical hr).ae B.cal

lemma fixed (hh : h ∈ Ioo 0 ε) (n m : ℕ) (s : Bool) :
    LocallyLipschitzOn (interior B.K) (fun r => B.levels r h n m s) := by
  intro x hx
  obtain ⟨D,V,hs,hl⟩ := J.lip n m s (show (x,h) ∈ B.box ε from ⟨hx,hh⟩)
  have hu : Tendsto (fun y => (y,h)) (𝓝[interior B.K] x) (𝓝[B.box ε] (x,h)) :=
    (show ContinuousWithinAt (fun y => (y,h)) (interior B.K) x by fun_prop).tendsto_nhdsWithin
      (fun _ hy => ⟨hy,hh⟩)
  refine ⟨D,_,hu hs,LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_⟩
  simpa [Prod.dist_eq] using hl.dist_le_mul (y,h) hy (z,h) hz

lemma ae_shape (hk : K ⊆ interior B.K) (hh : h ∈ Ioo 0 ε) :
    ∀ᵐ ρ ∂volume.restrict K, ∀ n m s,
      DifferentiableAt ℝ (fun r => B.levels r h n m s) ρ := by
  apply ae_restrict_of_ae_restrict_of_subset hk
  simp_rw [ae_all_iff]
  intro n m s
  exact (ae_restrict_iff' isOpen_interior.measurableSet).mpr
    (LocallyLipschitzOn.ae_differentiableAt_of_mem (J.fixed hh n m s) isOpen_interior)

end Block.Interval

end Corner.ShapeStrip
