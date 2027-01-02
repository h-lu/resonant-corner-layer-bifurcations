module
public import Resonant.Cubic.Concavity
public import Resonant.NormalODE.Growth
public import Resonant.Compression.Projection

@[expose] public noncomputable section
namespace Corner.Velocity
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Outside
variable {N : ℕ} {d : Data N} {x y z : E N} {r s t h a b : ℝ}
  {S D K : Set (E N)} {T : Collar d} {ψ f g u w : Field N} {χ η : Line} {v : Normal}
  {I : Set ℝ}
open Compression
variable {U : Family N} {W : Coeff N} {p q c C M A B L : ℝ} {F G : Line}
open Decay

def primitive (v : Normal) (t : ℝ) :=
  v.φ t * deriv v.φ t - t * Cubic.excess v t

def density (v : Normal) (t : ℝ) :=
  2*v.a + 4*v.lower t + 2*t*deriv v.lower t

lemma density_cont (hv : Calibrated v) : Continuous (density v) :=
  (continuous_const.add (continuous_const.mul hv.lower.1.continuous)).add
    ((continuous_const.mul continuous_id).mul (hv.lower.1.continuous_deriv (by decide)))

lemma slope_growth (hv : Calibrated v) : PolynomialGrowth (deriv v.lower) := by
  apply NormalODE.primitive_growth (fun t => (hv.lower.dd t).differentiableAt)
  rw [show deriv (deriv v.lower) = fun t => v.lower t ^ 2 + -1*t^2 from
    funext fun t => by rw [(hv.lower.dd t).deriv]; ring]
  exact (hv.lower.growth.power 2).add ((PolynomialGrowth.const (-1)).mul
    (PolynomialGrowth.coord_pow 2))

lemma density_growth (hv : Calibrated v) : PolynomialGrowth (density v) :=
  ((PolynomialGrowth.const _).add ((PolynomialGrowth.const _).mul hv.lower.growth)).add
    (((PolynomialGrowth.const _).mul PolynomialGrowth.identity).mul (slope_growth hv))

lemma primitive_decay (hv : Calibrated v) : Exponential (primitive v) := by
  have hg : PolynomialGrowth (fun t => 2*v.lower t - -v.a) := by
    simp only [sub_neg_eq_add]
    exact ((PolynomialGrowth.const 2).mul hv.lower.growth).add (PolynomialGrowth.const _)
  have hx : Exponential (Cubic.excess v) :=
    (hv.tail.slope.pow (by decide : 0 < 2)).sub
      ((hv.tail.value.pow (by decide : 0 < 2)).swap hg)
  exact (hv.tail.value.mul hv.tail.slope).sub (hx.swap PolynomialGrowth.identity)

lemma primitive_deriv (hv : Calibrated v) (t : ℝ) :
    HasDerivAt (primitive v) (density v t * v.φ t ^ 2) t := by
  have hm := hv.mode.transfer
  convert ((hm.du t).mul (hm.dd t)).sub ((hasDerivAt_id' t).mul (Cubic.excess_d hv t))
    using 1
  · rfl
  unfold density Cubic.excess
  ring

lemma density_int (hv : Calibrated v) : Integrable (fun t => density v t * v.φ t ^ 2) :=
  ((hv.tail.value.pow (by decide : 0 < 2)).swap (density_growth hv)).int
    ((density_cont hv).mul (hv.smooth.continuous.pow _))

theorem cancellation (hv : Calibrated v) : (∫ t, density v t * v.φ t ^ 2) = 0 := by
  obtain ⟨hl,hr⟩ := (primitive_decay hv).limits
  simpa using integral_of_hasDerivAt_of_tendsto (primitive_deriv hv) (density_int hv) hl hr


end Corner.Velocity
