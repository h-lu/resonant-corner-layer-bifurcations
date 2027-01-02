module
public import Resonant.Envelope.Perp

@[expose] public noncomputable section
namespace Corner.Envelope
open Set Filter Topology Metric MeasureTheory TopologicalSpace NormalODE
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {F G U V : ℝ → Line} {f g u a : Line} {v : Normal} {M : Cylinder}
  {k j i n m : ℕ} {r h s t z x y b C : ℝ} {l q : ℤ}


def primitive (f : Line) (x : ℝ) := x * avg f - ∫ t in (0:ℝ)..x, f t

lemma primitive_d (hf : Smooth f) (x : ℝ) :
    HasDerivAt (primitive f) (avg f - f x) x := by
  have he := (hasDerivAt_id' x).mul_const (avg f)
  rw [one_mul] at he
  exact he.sub (intervalIntegral.integral_hasDerivAt_right (hf.1.continuous.intervalIntegrable _ _)
    (hf.1.continuous.stronglyMeasurableAtFilter _ _) hf.1.continuous.continuousAt)

lemma primitive_reg (hf : Smooth f) : Smooth (primitive f) := by
  constructor
  · rw [contDiff_infty_iff_deriv]
    refine ⟨fun x => (primitive_d hf x).differentiableAt,?_⟩
    rw [show deriv (primitive f) = fun x => avg f - f x from funext fun x => (primitive_d hf x).deriv]
    exact contDiff_const.sub hf.1
  intro x
  rw [primitive,primitive,← intervalIntegral.integral_add_adjacent_intervals
    (hf.1.continuous.intervalIntegrable 0 x) (hf.1.continuous.intervalIntegrable x (x+period)),
    hf.2.intervalIntegral_add_eq x 0,zero_add,add_mul,avg,mul_div_cancel₀ _ Meridian.positive.ne']
  ring

def profile (v : Normal) (M : Cylinder) (t k : ℝ) : Line :=
  fun x => t * primitive (betaZero v M) x / (2*M.ρ*k)

lemma profile_reg (hb : Smooth (betaZero v M)) (t k : ℝ) :
    Smooth (profile v M t k) := by
  have hp := primitive_reg hb
  exact ⟨(contDiff_const.mul hp.1).div_const _,fun x => by simp only [profile,hp.2 x]⟩

lemma profile_d (hb : Smooth (betaZero v M)) (t k x : ℝ) :
    HasDerivAt (profile v M t k)
      (t * (avg (betaZero v M) - betaZero v M x) / (2*M.ρ*k)) x :=
  ((primitive_d hb x).const_mul t).div_const _

theorem phase_law (hb : Smooth (betaZero v M)) (h : ℝ) (n : ℕ) :
    let p := profile v M 1 (meridianK M h n)
    ContDiff ℝ ∞ p ∧ Function.Periodic p period ∧
      ∀ x, deriv p x = (avg (betaZero v M) - betaZero v M x)/(2*M.ρ*meridianK M h n) :=
  ⟨(profile_reg hb _ _).1,(profile_reg hb _ _).2,fun x => by
    simpa only [one_mul] using (profile_d hb 1 (meridianK M h n) x).deriv⟩


end Corner.Envelope
