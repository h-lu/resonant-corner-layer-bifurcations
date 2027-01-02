module
public import Resonant.TorusJet.Linear

@[expose] public noncomputable section
namespace Corner.TorusJet
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {F G : ℝ → Line} {f g : Line} {a b x y h c r s u t C B ε δ ρ η : ℝ} {n m j i : ℕ}
open NormalODE
variable {K : Set ℝ} {W : ShapeJets} {P : Revolution} {Y : ℝ → Cylinder} {w : Line}
  {z : ℝ} {p : ℝ × ℝ}


lemma affine (a b : ℝ) : HasDerivAt (fun h => a+h*b) b 0 := by
  simpa using ((hasDerivAt_id' (0:ℝ)).mul_const b).const_add a

def residual (f g : Line) (s q Q p d : ℝ) (R T : Line) (h : ℝ) :=
  -(iteratedDeriv 2 f s + h*iteratedDeriv 2 g s) + (f s+h*g s)^2 -
    (s*q+h*(s^2*Q/2))^2 - h*(p+h*(s*d)) -
    h*R h*(deriv f s + h*deriv g s) - h^2*T h

lemma coefficient (f g : Line) (s q Q p d : ℝ) {R T : Line}
    (hr : DifferentiableAt ℝ R 0) (ht : DifferentiableAt ℝ T 0) :
    deriv (residual f g s q Q p d R T) 0 =
      A f g s - s^3*q*Q - p - R 0 * deriv f s := by
  have hh := hasDerivAt_id' (0:ℝ)
  have ha := ((affine (iteratedDeriv 2 f s) (iteratedDeriv 2 g s)).neg.add
    ((affine (f s) (g s)).pow 2)).sub ((affine (s*q) (s^2*Q/2)).pow 2)
  have hb := (ha.sub (hh.mul (affine p (s*d)))).sub
    ((hh.mul hr.hasDerivAt).mul (affine (deriv f s) (deriv g s)))
  have hc := hb.sub ((hh.pow 2).mul ht.hasDerivAt)
  rw [show deriv (residual f g s q Q p d R T) 0 = _ from hc.deriv]
  norm_num [A]
  ring

lemma formal (hw : ShapeReg W ρ) (P : Revolution) (M : Cylinder) (y : Line) (x s : ℝ) :
    formalDefect P ρ M y W 1 x s =
      residual (slice W ρ x 0) (slice W ρ x 1) s (P.qjet 1 ρ (y x)) (P.qjet 2 ρ (y x))
        (P.pjet 0 ρ (y x)) (P.pjet 1 ρ (y x)) (fun h => meanCurvature M x (h*s))
        (fun h => parallelLap M (h*s) (approx W ρ s h) x) := by
  funext h
  have h₁ := sum_second (hw.slice x 0) (hw.slice x 1) s h
  have h₂ := sum_deriv (hw.slice x 0) (hw.slice x 1) s h
  simp only [slice] at h₁ h₂
  dsimp only [residual]
  rw [show approx W ρ s h = fun u => W 0 ρ s u + h*W 1 ρ s u from rfl]
  norm_num [formalDefect,Finset.sum_range_succ,slice,Nat.factorial,h₁,h₂]
  ring


end Corner.TorusJet
