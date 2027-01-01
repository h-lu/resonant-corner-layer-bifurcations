module
public import Resonant.ShapeGraph.Box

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


variable (R : Range A r C ε) (B₀ : Box a b A r ε t n m J D)
  (I : Info (Icc a b) A r C ε n m F)
include R B₀ I

lemma vertical (hx : x ∈ J) (hu : u ∈ D) (hw : w ∈ D) :
    |w-u| * (A/(2*t)) ≤ |F x w-F x u| ∧
      |rem A n m F x w-rem A n m F x u| ≤ C*(2*t)* |w-u| := by
  have hxx := B₀.shape hx
  have hl := (section_lip I.lip hxx).mono B₀.height
  have hs := ae_restrict_of_ae_restrict_of_subset B₀.height (I.vertical x hxx)
  have hm := ae_restrict_mem (μ := volume) B₀.meas₂
  constructor
  · refine inverse_bound B₀.ord₂ hl ?_ hu hw
    filter_upwards [hs,hm] with h hh hd
    have he := B₀.small _ hx _ hd
    have hv := (R.vertical (B₀.height hd) he (hh he)).1
    have hp := (B₀.height hd).1
    exact (div_le_div_of_nonneg_left R.amplitude.le hp (B₀.bound h hd)).trans
      ((div_le_iff₀' hp).mpr hv)
  have hc : ContDiff ℝ 1 (mainTerm A n m x) := by unfold mainTerm; fun_prop
  refine direct_bound B₀.ord₂ (hl.sub (hc.locallyLipschitz.locallyLipschitzOn)) ?_ hu hw
  filter_upwards [hs,hm] with h hh hd
  have he := B₀.small _ hx _ hd
  have hg := hh he
  rw [show deriv (rem A n m F x) h = _ from
    (hg.1.hasDerivAt.sub (main_h (A := A) (n := n) (m := m) x)).deriv]
  exact (R.vertical (B₀.height hd) he hg).2.trans
    (mul_le_mul_of_nonneg_left (B₀.bound h hd) R.cost.le)

lemma horizontal (ha : 0 < a) (hh : h ∈ D) (hx : x ∈ J) (hy : y ∈ J) :
    |F y h-F x h| ≤ 5*A/a* |y-x| ∧
      |rem A n m F y h-rem A n m F x h| ≤ C*h^2/a* |y-x| := by
  have hhh := B₀.height hh
  have hl := (I.fixed hhh).mono B₀.shape
  have hs := ae_restrict_of_ae_restrict_of_subset B₀.shape (I.horizontal h hhh)
  have hm := ae_restrict_mem (μ := volume) B₀.meas₁
  constructor
  · refine direct_bound B₀.ord₁ hl ?_ hx hy
    filter_upwards [hs,hm] with z hz hj
    have he := B₀.small z hj h hh
    exact (R.horizontal ha (B₀.shape hj).1 hhh he (hz he)).1
  have hc : ContDiff ℝ 1 (fun z => mainTerm A n m z h) := by unfold mainTerm; fun_prop
  refine direct_bound B₀.ord₁ (hl.sub (hc.locallyLipschitz.locallyLipschitzOn)) ?_ hx hy
  filter_upwards [hs,hm] with z hz hj
  have he := B₀.small z hj h hh
  have hg := hz he
  rw [show deriv (fun y => F y h - mainTerm A n m y h) z = _ from
    (hg.1.hasDerivAt.sub (main_x (A := A) (n := n) (m := m) h)).deriv]
  exact (R.horizontal ha (B₀.shape hj).1 hhh he hg).2


end Corner.ShapeGraph
