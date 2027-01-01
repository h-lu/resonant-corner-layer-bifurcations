module
public import Resonant.ShapeGraph.Distances

@[expose] public noncomputable section
namespace Corner.ShapeGraph
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Crossing
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {F G : ℝ → Line} {f g : Line} {a b x y h c r s t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
open Centers
variable {K : Set ℝ} {H : Line} {U : ℝ → Levels} {Y : ℝ → Cylinder}
  {W : ℝ → Traveling} {P : Revolution} {σ τ : Bool} {l k d q : ℕ} {z u w : ℝ}
variable {J D : Set ℝ}


variable (R : Range A r C ε) (I : Info (Icc a b) A r C ε n m F)
  (T : Track (Icc a b) A r ε δ n m F H)
include R I T

lemma neighborhood (ha : 0 < a) (hx : x ∈ Icc a b) :
    ∃ s ∈ 𝓝[Icc a b] x,
      (∀ y ∈ s, ∀ z ∈ s, |H y-H z| ≤ 10*H x/a * |y-z|) ∧
      ∀ y ∈ s, |mainTerm A n m y (H y) - mainTerm A n m x (H x)| ≤
        21*C/a*(H x)^2 * |y-x| := by
  obtain ⟨J,hj,D,hd,hb⟩ := T.box hx
  have hs := (T.continuous I x hx) hd
  refine ⟨J ∩ H ⁻¹' D,inter_mem hj hs,
    fun _ hy _ hz => distance R I T ha (T.point x hx).1.1 hb hz.1 hy.1 hz.2 hy.2,?_⟩
  exact fun y hy => main_distance R I T ha hb (mem_of_mem_nhdsWithin hx hj)
    hy.1 (mem_of_mem_nhds hd) hy.2

lemma locally (ha : 0 < a) : LocallyLipschitzOn (Icc a b) H := by
  intro x hx
  obtain ⟨s,hs,hd,_⟩ := neighborhood R I T ha hx
  have hp := (T.point x hx).1.1
  refine ⟨⟨10*H x/a,by positivity⟩,s,hs,LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_⟩
  rw [Real.dist_eq,Real.dist_eq]
  exact hd y hy z hz


end Corner.ShapeGraph
