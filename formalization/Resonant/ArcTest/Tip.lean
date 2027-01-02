module
public import Resonant.ArcTest.Convolution

@[expose] public noncomputable section
namespace Corner.ArcTest
open Set Filter Topology Metric MeasureTheory TopologicalSpace 
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
open Meridian (positive)
open AngularCut AngularLimit
variable {d g φ : ℝ → ℂ} {F G : Line}
  {a b c x y z t r s l m p q ε δ C L R T : ℝ} {u : ℂ}

def tip (ε a : ℝ) (u : ℂ) (x : ℝ) := u * (hinge ε a x : ℂ)

lemma smooth_tip (ε a : ℝ) (u : ℂ) : ContDiff ℝ ∞ (tip ε a u) :=
  contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (smooth_hinge ε a))

lemma tip_second (ε a : ℝ) (u : ℂ) :
    deriv (deriv (tip ε a u)) = fun x => u * (kernel ε a x:ℂ) := by
  have hd : deriv (tip ε a u) = fun x => u * (step ε a x:ℂ) :=
    funext fun x => ((slope ε a x).ofReal_comp.const_mul u).deriv
  rw [hd]
  exact funext fun x => (((smooth_step ε a).differentiable (by simp) x).hasDerivAt.ofReal_comp.const_mul u).deriv

def observe (g d : ℝ → ℂ) :=
  ∫ x in (0:ℝ)..period, star (deriv (deriv g) x) * d x

lemma observe_sub (hd : Continuous d) (hg : ContDiff ℝ ∞ g) (hp : ContDiff ℝ ∞ φ) :
    observe (g-φ) d = observe g d - observe φ d := by
  have hg' := (contDiff_infty_iff_deriv.mp hg).2
  have hp' := (contDiff_infty_iff_deriv.mp hp).2
  have he : deriv (g-φ) = deriv g - deriv φ := funext fun x =>
    (((hg.differentiable (by simp)) x).hasDerivAt.sub ((hp.differentiable (by simp)) x).hasDerivAt).deriv
  have he' : deriv (deriv g - deriv φ) = deriv (deriv g) - deriv (deriv φ) := funext fun x =>
    (((hg'.differentiable (by simp)) x).hasDerivAt.sub ((hp'.differentiable (by simp)) x).hasDerivAt).deriv
  simp only [observe,he,he',Pi.sub_apply,star_sub,sub_mul]
  exact intervalIntegral.integral_sub
    (((hg'.continuous_deriv (by simp)).star.mul hd).intervalIntegrable _ _)
    (((hp'.continuous_deriv (by simp)).star.mul hd).intervalIntegrable _ _)

lemma observe_tip (d : ℝ → ℂ) (ε a : ℝ) (u : ℂ) :
    observe (tip ε a u) d = star u * average d ε a := by
  rw [observe,tip_second,average,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [star_mul,Complex.star_def,Complex.conj_ofReal]
  ring

lemma tip_limit (ha : 0 < a) (hb : a < period) (hd : Continuous d) (u : ℂ) :
    Tendsto (fun ε => observe (tip ε a u) d) (𝓝[>] (0:ℝ)) (𝓝 (star u * d a)) := by
  simp only [observe_tip]
  exact (approximate ha.le hb hd).const_mul _

end Corner.ArcTest
