module
public import Resonant.ShapeGraph.Derivative
public import TauCeti.Analysis.Calculus.Rademacher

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


lemma derivative (R : Range A r C ε) (I : Info (Icc a b) A r C ε n m F)
    (T : Track (Icc a b) A r ε δ n m F H) (ha : 0 < a) (hx : x ∈ Ioo a b)
    (hd : DifferentiableAt ℝ H x) :
    |logD 1 H x / H x + (H x*x*n)^2/A| ≤ constant A a b C*(H x)^2 := by
  have hx' := Ioo_subset_Icc_self hx
  obtain ⟨s,hs,hg,he⟩ := neighborhood R I T ha hx'
  rw [nhdsWithin_eq_nhds.mpr (Icc_mem_nhds hx.1 hx.2)] at hs
  obtain ⟨hh,hz,_⟩ := T.point x hx'
  have hc := I.close x hx' _ hh (T.inside x hx')
  rw [rem,hz,zero_sub,abs_neg] at hc
  rw [RefBuild.log_one hd]
  exact estimate R.amplitude ha hx' hh.1
    (gradient hs hd.hasDerivAt (fun y hy => hg y hy x (mem_of_mem_nhds hs))) hc
    (gradient hs (along (ha.trans hx.1) hh.1 hd) he)

def Graph (A : ℝ) (K : Set ℝ) (ε C δ : ℝ) (n m : ℕ) (F : ℝ → Line) (H : Line) :=
  LocallyLipschitzOn K H ∧
  (∀ x ∈ K, H x ∈ Ioo 0 ε ∧ F x (H x) = 0 ∧
    |H x * Real.sqrt ((x*n)^2+(m : ℝ)^2) / Real.sqrt A - 1| ≤ δ ∧
    ∀ h ∈ Ioo 0 ε, F x h = 0 → h = H x) ∧
  ∀ᵐ x ∂volume.restrict K, DifferentiableAt ℝ H x ∧
    |logD 1 H x / H x + (H x*x*n)^2/A| ≤ C*(H x)^2

lemma graph (R : Range A r C ε) (I : Info (Icc a b) A r C ε n m F)
    (B : Bracketed (Icc a b) A ε η n m F) (ha : 0 < a)
    (hη : η ∈ Ioo (0:ℝ) 1) (he : η ≤ δ) (hr : 3*η*A < r/2) :
    ∃ H, Graph A (Icc a b) ε (constant A a b C) δ n m F H := by
  obtain ⟨H,T⟩ := B.track R.amplitude hη he hr
  have hl := locally R I T ha
  refine ⟨H,hl,T.point,?_⟩
  rw [← restrict_Ioo_eq_restrict_Icc]
  have hd := (hl.mono Ioo_subset_Icc_self).ae_differentiableAt_of_mem
    (μ := volume) isOpen_Ioo
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mpr hd,ae_restrict_mem measurableSet_Ioo]
    with x hx ht
  exact ⟨hx,derivative R I T ha ht hx⟩


end Corner.ShapeGraph
