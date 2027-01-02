module
public import Resonant.Mixed.Sampling
public import Resonant.Branches.Physical

@[expose] public noncomputable section
namespace Corner.RealBounds
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne Mixed Turning
variable {ι : Type} {R : Regime ι} {σ x : ι → ℝ} {I : ι → ℕ} {n k : ℕ}
  {N : ℕ} {B : Base N} {U : Family N} {D : Set (E N)} {v : Normal}
  {H : ℕ → ℝ} {J : ℕ → ℕ} {p c K T L A₀ β q : ℝ} {F : ι → Family N} {W : ι → FieldsW N}
  {Φ : ℕ → Family N} {Ψ : ℕ → FieldsW N} {ξ : ι → E N}


def amps (σ x : ι → ℝ) := fun i => (σ i,x i)
def rect (h p T : ℝ) := timeBox h p ×ˢ timeBox h T

lemma box_unique {h : ℝ} (hh : 0 < h) (p : ℝ) : UniqueDiffOn ℝ (timeBox h p) :=
  uniqueDiffOn_Icc (neg_lt_self (Real.rpow_pos_of_pos hh _))

lemma rect_unique {h : ℝ} (hh : 0 < h) (p T : ℝ) : UniqueDiffOn ℝ (rect h p T) :=
  (box_unique hh _).prod (box_unique hh _)

structure Sample (B : Base N) (U : Family N) (R : Regime ι) (σ x : ι → ℝ)
    (I : ι → ℕ) (L A₀ K T p : ℝ) : Prop where
  frame : FrameBounds B U R σ I L A₀
  small : Tendsto (fun i => parameter B U R I K i (σ i)) R.l (𝓝 0)
  power : 5*K < T
  center : ∀ᶠ i in R.l, amps σ x i ∈ rect (R.h i) p T

def alongW (B : Base N) (U : Family N) (R : Regime ι) (I : ι → ℕ) (K : ℝ) :=
  fun i (z : ℝ × ℝ) => profile B U (I i) (timeH (R.h i) z.1) ((R.h i^K)^4) z.2

def alongG (B : Base N) (U : Family N) (R : Regime ι) (I : ι → ℕ) (K : ℝ) :=
  fun i => Function.uncurry (graphG B U (I i) (R.h i) ((R.h i^K)^4))

def alongZ (B : Base N) (U : Family N) (R : Regime ι) (I : ι → ℕ) (K : ℝ) :=
  fun i (z : ℝ × ℝ) => alongW B U R I K i z - z.2 • mode B U R I i z.1

namespace Sample
variable (s : Sample B U R σ x I L A₀ K T p)
include s

lemma on_box : ∀ᶠ i in R.l, UniqueDiffOn ℝ (rect (R.h i) p T) ∧
    amps σ x i ∈ rect (R.h i) p T :=
  (R.pos.mono fun _ hh => rect_unique hh _ _).and s.center

lemma cost : Cost R false x :=
  Cost.of_le (Rate.power R T) <| s.center.mono fun _ hi => abs_le.mpr hi.2

lemma normed : Tendsto (fun i => x i / (R.h i ^ K)^5) R.l (𝓝 0) := by
  apply squeeze_zero_norm' _ (R.rpow (sub_pos.mpr s.power))
  filter_upwards [R.pos,s.center] with i hi he
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (pow_pos (Real.rpow_pos_of_pos hi K) 5),
    Real.rpow_sub hi,mul_comm 5 K,← Real.rpow_mul_natCast hi.le K 5]
  norm_num
  exact div_le_div_of_nonneg_right (abs_le.mpr he.2) (by positivity)

lemma amplitude (n : ℕ) : Path R (amps σ x) false n (fun _ => Prod.snd) :=
  Run.linear (ContinuousLinearMap.snd ℝ ℝ ℝ) ((Isolate.constant_bound s.frame.time).prod s.cost)

end Sample

end Corner.RealBounds
