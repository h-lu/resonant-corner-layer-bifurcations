module
public import Resonant.ShapeGraph.Data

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


structure Range (A r C ε : ℝ) : Prop where
  amplitude : 0 < A
  radius : 0 < r
  cost : 0 < C
  endpt : 0 < ε
  narrow : r ≤ A/4
  small : C*ε^2 ≤ A/2

lemma shrink (hA : 0 < A) (hc : 0 < c) (hC : 0 < C) (hε : 0 < ε) :
    ∃ r ≤ c, ∃ δ ≤ ε, Range A r C δ := by
  let δ := min ε (Real.sqrt (A/2/C))
  have hp : 0 < δ := by unfold δ; positivity
  refine ⟨min c (A/4),min_le_left ..,δ,min_le_left ..,hA,by positivity,hC,hp,min_le_right ..,?_⟩
  rw [← le_div_iff₀' hC]
  exact (Real.le_sqrt hp.le (by positivity)).mp (min_le_right ..)

lemma Range.bound (R : Range A r C ε) (hh : h ∈ Ioo 0 ε) : C*h^2 ≤ A/2 :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh.1.le hh.2.le _) R.cost.le).trans R.small

lemma Range.vertical (R : Range A r C ε) (hh : h ∈ Ioo 0 ε)
    (he : |mainTerm A n m x h| < r)
    (hs : Slope f h (2*(mainTerm A n m x h+A)) (C*h^2)) :
    A ≤ h * deriv f h ∧ |deriv f h - 2*h*((x*n)^2+(m:ℝ)^2)| ≤ C*h := by
  have ht := hs.2
  constructor
  · linarith only [R.narrow,(abs_le.mp ht).1,(abs_lt.mp he).1,R.bound hh]
  apply le_of_mul_le_mul_left _ hh.1
  rw [← abs_of_pos hh.1,← abs_mul,abs_of_pos hh.1,mul_sub,
    show h*(2*h*((x*n)^2+(m:ℝ)^2)) = 2*(mainTerm A n m x h+A) by unfold mainTerm; ring,
    show h*(C*h) = C*h^2 by ring]
  exact ht

lemma Range.horizontal (R : Range A r C ε) (ha : 0 < a) (hx : a ≤ x)
    (hh : h ∈ Ioo 0 ε) (he : |mainTerm A n m x h| < r)
    (hs : Slope f x (2*(h*x*n)^2) (C*h^2)) :
    |deriv f x| ≤ 5*A/a ∧ |deriv f x - 2*x*(h*n)^2| ≤ C*h^2/a := by
  have ht := hs.2
  have hp := ha.trans_le hx
  constructor
  · rw [le_div_iff₀' ha]
    refine (mul_le_mul_of_nonneg_right hx (abs_nonneg _)).trans ?_
    rw [← abs_of_pos hp,← abs_mul,abs_of_pos hp,abs_le]
    unfold mainTerm at he
    constructor <;> linarith [(abs_le.mp ht).1,(abs_le.mp ht).2,R.narrow,(abs_lt.mp he).2,
      R.bound hh,sq_nonneg (h*x*n),sq_nonneg (h*m),R.amplitude]
  rw [le_div_iff₀' ha]
  refine (mul_le_mul_of_nonneg_right hx (abs_nonneg _)).trans ?_
  rw [← abs_of_pos hp,← abs_mul,abs_of_pos hp,mul_sub,
    show x*(2*x*(h*n)^2) = 2*(h*x*n)^2 by ring]
  exact ht


end Corner.ShapeGraph
