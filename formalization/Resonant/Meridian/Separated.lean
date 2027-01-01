module
public import Resonant.Meridian.Realization

@[expose] public noncomputable section
namespace Corner.Meridian
open Set Filter Topology MeasureTheory
open scoped ContDiff Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {f g w u : Wave} {U V W : WaveJet} {M : Cylinder} {v : Normal}
  {a b c h z x t ε : ℝ} {s : ℂ} {i j k m n : ℕ} {p q : ℝ × ℝ}

variable {y y' w₀ : H}
variable {F G : Line} {d e : ℝ → ℂ} {l r : ℤ}
variable {L : Ladder}
variable {S : Scale} {A : Weight}
variable {u₀ u₁ : graph A} {v₀ v₁ : graph S.A}


lemma tensor_z (hF : Differentiable ℝ F) (d : ℝ → ℂ) :
    dz (tensor F d) = tensor (deriv F) d := by
  funext z x
  exact (((hF z).hasDerivAt.ofReal_comp).mul_const (d x)).deriv

lemma basis_zz (L : Ladder) (q : Index) (z x : ℝ) :
    dz (dz (basisFn L q)) z x =
      ((2*L.potential z - L.lam q.1 : ℝ) : ℂ) * basisFn L q z x := by
  have h := L.smooth q.1
  have he := (L.mode q.1).2.2.2 z
  simp only [Corner.A,iteratedDeriv_succ,iteratedDeriv_zero] at he
  have hh : deriv (deriv (L.φ q.1)) z = (2*L.potential z - L.lam q.1) * L.φ q.1 z := by
    linarith
  rw [basisFn,tensor_z (h.differentiable (by simp)),
    tensor_z ((show ContDiff ℝ (1+1) (L.φ q.1) from (L.mode q.1).1).deriv'.differentiable (by decide))]
  simp only [tensor,Pi.mul_apply,axial,angular,hh,Complex.ofReal_mul,mul_assoc]

lemma basis_x (L : Ladder) (q : Index) (z x : ℝ) :
    dx (basisFn L q) z x = Complex.I * q.2 * basisFn L q z x := by
  have h := ((harm_deriv q.2 x).const_mul (L.φ q.1 z : ℂ)).deriv
  exact h.trans (mul_left_comm _ _ _)

lemma basis_xx (L : Ladder) (q : Index) (z x : ℝ) :
    dx (dx (basisFn L q)) z x = -(q.2:ℂ)^2 * basisFn L q z x := by
  have h := ((has_dx (test L q) z x).const_mul (Complex.I * q.2)).deriv
  unfold dx at h ⊢
  simp_rw [show (fun t => deriv (basisFn L q z) t) = fun t => Complex.I * q.2 * basisFn L q z t
    from funext (basis_x L q z)]
  rw [h]
  change Complex.I * _ * dx (basisFn L q) z x = _
  rw [basis_x,← mul_assoc,← sq,mul_pow,Complex.I_sq]
  ring

def level (S : Scale) (q : Index) : ℝ := S.L.lam q.1 + (q.2:ℝ)^2 + S.d

lemma equation (S : Scale) (q : Index) :
    times S.A (times S.A (basisFn S.L q)) =
      ((level S q:ℂ)-1) • basisFn S.L q + dz (dz (basisFn S.L q)) + dx (dx (basisFn S.L q)) := by
  funext z x
  simp only [times,Pi.add_apply,Pi.smul_apply,smul_eq_mul,basis_zz,basis_xx,level]
  have h := congrArg Complex.ofReal (S.shift.equation z)
  push_cast at h ⊢
  linear_combination (basisFn S.L q z x) * h


end Corner.Meridian
