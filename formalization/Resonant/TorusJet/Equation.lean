module
public import Resonant.TorusJet.First

@[expose] public noncomputable section
namespace Corner.TorusJet
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {F G : ℝ → Line} {f g : Line} {a b x h c r s u t C B ε δ ρ η : ℝ} {n m j i : ℕ}
open NormalODE
variable {K : Set ℝ} {W : ShapeJets} {P : Revolution} {Y : ℝ → Cylinder} {w : Line}
  {z : ℝ} {p : ℝ × ℝ}
variable {y : Line}


lemma equation (hm : ModelSmooth M) (hw : ShapeReg W ρ) (hj : JetRecursion v P ρ M y W)
    (x s : ℝ) :
    A (slice W ρ x 0) (slice W ρ x 1) s =
      s^3 * P.qjet 1 ρ (y x) * P.qjet 2 ρ (y x) + P.pjet 0 ρ (y x) +
      meanCurvature M x 0 * deriv (slice W ρ x 0) s := by
  have hb := Strip.frame hm
  have hr : ContDiffAt ℝ ∞ (fun h => meanCurvature M x (h*s)) 0 :=
    (show ContDiffAt ℝ ∞ (meanCurvature M x) (0*s) by simpa using curvature hb x).comp
      (f := fun h => h*s) _ (contDiffAt_id.mul contDiffAt_const)
  have ht := tangential hb s (hw.approx s x)
  have he := hj.2.2.2.2.2 1 x s
  rw [iteratedDeriv_one,formal hw,coefficient _ _ _ _ _ _ _ (hr.differentiableAt (by simp))
    (ht.differentiableAt (by simp))] at he
  simp only [zero_mul] at he
  linarith

lemma zeroth (hj : JetRecursion v P ρ M y W) (x : ℝ) :
    slice W ρ x 0 = scaled v.lower (M.a x)⁻¹ := by
  funext s
  rw [slice,hj.2.2.2.1,scaled,inv_pow,div_eq_mul_inv s,mul_comm s,div_eq_mul_inv,mul_comm]


end Corner.TorusJet
