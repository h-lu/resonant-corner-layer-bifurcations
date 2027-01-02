module
public import Resonant.RadialApprox.Result

@[expose] public noncomputable section
namespace Corner.ShellMoment
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {N n k l : ℕ} {v : Normal} {d : Data N} {R U : Family N}
  {a b c s r t h C M B : ℝ} {x : E N} {ψ f g : Field N}
open Counting

def test (f ψ : Field N) := f*f*ψ

lemma test_diff (hf : Smooth d.closed f) (hψ : ClassicalField d ψ) (hx : x ∈ d.closed) :
    ContDiffAt ℝ 1 (test f ψ) x :=
  (((hf _ hx).mul (hf _ hx)).of_le (by simp : (1:ℕ∞ω) ≤ ∞)).mul
    ((hψ.1 _ hx).of_le (by decide))

lemma gradient_bound (hf : DifferentiableAt ℝ f x) (hp : DifferentiableAt ℝ ψ x) :
    -(‖gradient f x‖^2 * ψ x^2) ≤ ⟪gradient (test f ψ) x,gradient ψ x⟫ := by
  have hh := sq_nonneg ‖(f x) • gradient ψ x + (ψ x) • gradient f x‖
  rw [← real_inner_self_eq_norm_sq] at hh
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq,real_inner_comm (gradient ψ x) (gradient f x)] at hh
  rw [test,RefBuild.grad_mul (hf.mul hf) hp,RefBuild.grad_mul hf hf]
  simp only [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,Pi.mul_apply]
  simp only [norm_smul,Real.norm_eq_abs,mul_pow,_root_.sq_abs] at hh
  rw [real_inner_comm (gradient ψ x) (gradient f x)]
  linarith only [hh]

def density (d : Data N) (U : Family N) (h : ℝ) (f ψ : Field N) (x : E N) :=
  h^2 * ⟪gradient (test f ψ) x,gradient ψ x⟫ + Z d U h x * test f ψ x * ψ x

lemma lower (hf : Smooth d.closed f) (hψ : ClassicalField d ψ)
    (hx : x ∈ d.closed) (hB : h^2 * ‖gradient f x‖^2 ≤ B * (f x)^2) :
    (Z d U h x - B) * ((f x * ψ x)^2) ≤ density d U h f ψ x := by
  have he := gradient_bound ((hf _ hx).differentiableAt (by simp))
    ((hψ.1 _ hx).differentiableAt (by decide))
  simp only [density,test,Pi.mul_apply]
  unfold test at he
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg h),
    mul_le_mul_of_nonneg_right hB (sq_nonneg (ψ x))]

lemma test_integral (hl : Lower d U c C h) (hm : Mode d h (U h) a ψ)
    (hf : Smooth d.closed f) (M : ℝ)
    (he : ∀ x ∈ d.closed, (1+a) * (f x * ψ x)^2 ≤ density d U h f ψ x + M * ψ x^2) :
    (∫ x in d.Ω, (f x * ψ x)^2) ≤ M := by
  have ht {x} (hx : x ∈ d.closed) := test_diff hf hm.1 hx
  have hc : ContinuousOn (test f ψ) d.closed :=
    fun _ hx => (ht hx).continuousAt.continuousWithinAt
  have hi : IntegrableOn (density d U h f ψ) d.Ω := int hl.geom
    ((continuousOn_const.mul ((Physical.grad_cont (fun _ hx => ht hx)).inner
      (grad hm.1))).add ((hl.potential.mul hc).mul (cont hm.1)))
  have hj := (int hl.geom ((cont hm.1).pow 2)).const_mul M
  have hw := int hl.geom (hc.mul (cont hm.1))
  have hh := setIntegral_mono_on (hw.const_mul (1+a)) (hi.add hj) hl.geom.isOpen.measurableSet
    (fun x hx => by
      have h' := he _ (subset_closure hx)
      rw [mul_pow] at h'
      simpa only [test,Pi.mul_apply,Pi.add_apply,Pi.pow_apply,sq,mul_assoc] using h')
  have hq : (∫ x in d.Ω, density d U h f ψ x) = a * Pairing d (test f ψ) ψ :=
    test_mode hl.geom hl.pos hm (fun _ hx => ht hx)
  erw [integral_const_mul,integral_add hi hj,integral_const_mul,hq,normalized hm] at hh
  simp only [mul_pow]
  simp only [Pairing,test,Pi.mul_apply,sq,mul_assoc] at hh ⊢
  linarith

end Corner.ShellMoment
