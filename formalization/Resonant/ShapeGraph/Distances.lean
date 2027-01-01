module
public import Resonant.ShapeGraph.Vertical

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

lemma distance (ha : 0 < a) (ht : 0 < t) (B₀ : Box a b A r ε t n m J D)
    (hx : x ∈ J) (hy : y ∈ J) (hh : H x ∈ D) (hk : H y ∈ D) :
    |H y-H x| ≤ 10*t/a * |y-x| := by
  have hv := (vertical R B₀ I hy hh hk).1
  have hs := (horizontal R B₀ I ha hh hx hy).1
  rw [(T.point y (B₀.shape hy)).2.1,zero_sub,abs_neg] at hv
  rw [(T.point x (B₀.shape hx)).2.1,sub_zero] at hs
  have hA := R.amplitude
  apply le_of_mul_le_mul_right _ (show 0 < A/(2*t) by positivity)
  exact (hv.trans hs).trans_eq (by field_simp; ring)

lemma main_distance (ha : 0 < a) (B₀ : Box a b A r ε (H x) n m J D)
    (hx : x ∈ J) (hy : y ∈ J) (hh : H x ∈ D) (hk : H y ∈ D) :
    |mainTerm A n m y (H y) - mainTerm A n m x (H x)| ≤ 21*C/a*(H x)^2 * |y-x| := by
  have hp := (B₀.height hh).1
  have hd := distance R I T ha hp B₀ hx hy hh hk
  have hv := (vertical R B₀ I hy hh hk).2
  have hs := (horizontal R B₀ I ha hh hx hy).2
  have hg := (abs_sub_le (rem A n m F y (H y)) (rem A n m F y (H x)) (rem A n m F x (H x))).trans
    (add_le_add (hv.trans (mul_le_mul_of_nonneg_left hd (by have := R.cost; positivity))) hs)
  rw [rem,rem,(T.point y (B₀.shape hy)).2.1,(T.point x (B₀.shape hx)).2.1,zero_sub,
    zero_sub,neg_sub_neg,abs_sub_comm] at hg
  exact hg.trans_eq (by ring)


end Corner.ShapeGraph
