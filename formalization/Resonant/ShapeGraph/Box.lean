module
public import Resonant.ShapeGraph.Interval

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


structure Box (a b A r ε t : ℝ) (n m : ℕ) (J D : Set ℝ) : Prop where
  ord₁ : OrdConnected J
  ord₂ : OrdConnected D
  meas₁ : MeasurableSet J
  meas₂ : MeasurableSet D
  shape : J ⊆ Icc a b
  height : D ⊆ Ioo 0 ε
  bound : ∀ h ∈ D, h ≤ 2*t
  small : ∀ x ∈ J, ∀ h ∈ D, |mainTerm A n m x h| < r

lemma Track.box (T : Track (Icc a b) A r ε δ n m F H) (hx : x ∈ Icc a b) :
    ∃ J ∈ 𝓝[Icc a b] x, ∃ D ∈ 𝓝 (H x), Box a b A r ε (H x) n m J D := by
  let V := {p : ℝ × ℝ | |mainTerm A n m p.1 p.2| < r}
  have hv : V ∈ 𝓝 (x,H x) := by
    have hc : Continuous (fun p : ℝ × ℝ => |mainTerm A n m p.1 p.2|) := by
      unfold mainTerm
      fun_prop
    exact hc.continuousAt (gt_mem_nhds (T.inside x hx))
  obtain ⟨U,hu,W,hw,hs⟩ := mem_nhds_prod_iff.mp hv
  have hh := (T.point x hx).1
  have hl := inter_mem hw (inter_mem (isOpen_Ioo.mem_nhds hh)
    (gt_mem_nhds (show H x < 2*H x by linarith [hh.1])))
  obtain ⟨p,q,_,hd,hd'⟩ := exists_Icc_mem_subset_of_mem_nhds hl
  obtain ⟨w,z,_,hj,hj'⟩ := exists_Icc_mem_subset_of_mem_nhds hu
  refine ⟨Icc a b ∩ Icc w z,inter_mem_nhdsWithin _ hj,Icc p q,hd,
    ordConnected_Icc.inter ordConnected_Icc,ordConnected_Icc,
    measurableSet_Icc.inter measurableSet_Icc,measurableSet_Icc,inter_subset_left,
    fun _ h => (hd' h).2.1,fun _ h => le_of_lt (hd' h).2.2,?_⟩
  exact fun y hy h hh' => hs (show (y,h) ∈ U ×ˢ W from ⟨hj' hy.2,(hd' hh').1⟩)


end Corner.ShapeGraph
