module
public import Resonant.RadialGround.Energy

@[expose] public noncomputable section
namespace Corner.RadialGround
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {N l k n : ℕ} {v : Normal} {d e : Data N} {x y z : E N} {p q : Field N}
  {U R V : Family N} {a b c h r s t L A I : ℝ} {χ : Line} {H : ℕ → ℝ}
open Harmonic ShellPolar
variable {w : E N} {m i j : ℕ} {F G : Field N}

open Shell Physical
variable {f g u V₀ W₀ : Line} {ψ Y : Field N} {μ ν : ℝ}
open ShellRadial
variable {φ η : Line} {j : ℕ}

def smoothAbs (a : ℝ) (f : Line) : Line := fun r => Real.sqrt (a^2 + (f r)^2)

lemma sq_abs (a : ℝ) (f : Line) (r : ℝ) : smoothAbs a f r ^ 2 = a^2+(f r)^2 :=
  Real.sq_sqrt (by positivity)

lemma sandwich (ha : 0 < a) (f : Line) (r : ℝ) :
    |f r| ≤ smoothAbs a f r ∧ smoothAbs a f r ≤ a + |f r| := by
  unfold smoothAbs
  constructor
  · rw [Real.le_sqrt (abs_nonneg _) (by positivity),_root_.sq_abs]
    exact le_add_of_nonneg_left (sq_nonneg _)
  rw [Real.sqrt_le_iff]
  exact ⟨by positivity,by nlinarith [_root_.sq_abs (f r),mul_nonneg ha.le (abs_nonneg (f r))]⟩

lemma sm_deriv (ha : 0 < a) (hf : Profile f) (hr : r ∈ band) :
    deriv (smoothAbs a f) r = f r * deriv f r / smoothAbs a f r := by
  unfold smoothAbs
  have ht : DifferentiableAt ℝ (fun r => a^2 + (f r)^2) r :=
    (differentiableAt_const (a^2)).fun_add ((hf.diff hr).fun_pow 2)
  rw [deriv_sqrt ht (by positivity),
    deriv_const_add,deriv_fun_pow (hf.diff hr)]
  push_cast
  ring

lemma sm_profile (ha : 0 < a) (hf : Profile f) : Profile (smoothAbs a f) := by
  refine ⟨fun r hr => (contDiffAt_const.add ((hf.reg _ hr).pow 2)).sqrt (by dsimp; positivity),
    ?_,?_⟩
  · rw [sm_deriv ha hf (by norm_num [band]),hf.left,mul_zero,zero_div]
  rw [sm_deriv ha hf (by norm_num [band]),hf.right,mul_zero,zero_div]

lemma sm_bound (ha : 0 < a) (hf : Profile f) (hr : r ∈ band) :
    (deriv (smoothAbs a f) r)^2 ≤ (deriv f r)^2 := by
  have hp : 0 < smoothAbs a f r := by unfold smoothAbs; positivity
  rw [sm_deriv ha hf hr,div_pow,mul_pow,div_le_iff₀ (by positivity),sq_abs]
  nlinarith [mul_nonneg (sq_nonneg a) (sq_nonneg (deriv f r))]


end Corner.RadialGround
