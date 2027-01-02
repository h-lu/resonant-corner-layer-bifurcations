module
public import Resonant.ShapeGraph.Range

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


lemma smaller (hA : 0 < A) (hc : 0 < c) (hC : 0 < C) (hε : 0 < ε) :
    ∃ r ≤ c, ∃ δ ≤ ε, Range A r C δ ∧ ∀ h ∈ Ioo 0 δ, h ≤ 1 ∧ C*h ≤ r/2 := by
  obtain ⟨r,hr,t,ht,R⟩ := shrink hA hc hC hε
  have hp := R.radius
  have hp' := R.endpt
  let δ := min t (min 1 (r/2/C))
  have hd : 0 < δ := by unfold δ; positivity
  have hdt : δ ≤ t := min_le_left ..
  refine ⟨r,hr,δ,hdt.trans ht,⟨hA,hp,hC,hd,R.narrow,
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hdt _) hC.le).trans R.small⟩,?_⟩
  intro h hh
  obtain ⟨hi,hu⟩ := lt_min_iff.mp (lt_min_iff.mp hh.2).2
  exact ⟨hi.le,((lt_div_iff₀' hC).mp hu).le⟩

lemma comparison (hb : betaZero v M = 0) (he : M.ρ = x) (h : ℝ) (n m : ℕ) :
    waveCompare v M h n m = mainTerm v.a n m x h := by
  rw [Centers.comparison,hb,show avg 0 = 0 by simp [avg],mul_zero,add_zero,
    ← main_eq,he]

lemma time (he : M.ρ = x) (ht : M.toroidal = true) (hs : WaveSpeed M L h C n m σ) :
    Slope (fun h => L h n m σ) h (2*(mainTerm v.a n m x h+v.a)) (C*h^2) := by
  obtain ⟨hd,hu⟩ := hs
  rw [RefBuild.log_one hd,meridianK,he,ht,ite_eq_left rfl] at hu
  simpa only [Slope,mainTerm,sub_add_cancel] using And.intro hd hu

lemma shape (he : M.ρ = x)
    (hd : DifferentiableAt ℝ f x)
    (hu : |logD 1 f x - 2*(meridianK M h n)^2| ≤ C*h^2) :
    Slope f x (2*(h*x*n)^2) (C*h^2) := by
  rw [RefBuild.log_one hd,meridianK,he] at hu
  exact ⟨hd,hu⟩

lemma section_lip (hf : LocallyLipschitzOn (K ×ˢ Ioo 0 ε) (Function.uncurry F))
    (hx : x ∈ K) : LocallyLipschitzOn (Ioo 0 ε) (F x) := by
  intro h hh
  obtain ⟨D,s,hs,hl⟩ := hf (show (x,h) ∈ K ×ˢ Ioo 0 ε from ⟨hx,hh⟩)
  have hu : Tendsto (fun t => (x,t)) (𝓝[Ioo 0 ε] h) (𝓝[K ×ˢ Ioo 0 ε] (x,h)) :=
    (show ContinuousWithinAt (fun t => (x,t)) (Ioo 0 ε) h by fun_prop).tendsto_nhdsWithin
      (fun _ ht => ⟨hx,ht⟩)
  refine ⟨D,_,hu hs,LipschitzOnWith.of_dist_le_mul fun t ht u hu => ?_⟩
  simpa [Prod.dist_eq] using hl.dist_le_mul (x,t) ht (x,u) hu


end Corner.ShapeGraph
