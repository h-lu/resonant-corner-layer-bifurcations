module
public import Resonant.Counting.Energy

@[expose] public noncomputable section
namespace Corner.Virial
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open Counting Physical
variable {A K c a t s : ℝ} {u z : E N} {D : Set (E N)} {U : Family N}
    {f g φ : Field N} {W : Coeff N} {v : Normal} {X : E N → E N}

def weak (d : Data N) (U : Family N) (h a : ℝ) (φ f : Field N) (x : E N) :=
  h^2 * ⟪gradient f x,gradient φ x⟫ + (Z d U h x-a) * f x * φ x

lemma weak_test (s : Lower d U c C h) (hm : Mode d h (U h) a φ)
    (hf : ∀ x ∈ d.closed, ContDiffAt ℝ 1 f x) :
    IntegrableOn (weak d U h a φ f) d.Ω ∧ (∫ x in d.Ω, weak d U h a φ f x) = 0 := by
  have hc : ContinuousOn f d.closed := fun _ hx => (hf _ hx).continuousAt.continuousWithinAt
  have hi : IntegrableOn (fun x => h^2 * ⟪gradient f x,gradient φ x⟫ +
      Z d U h x * f x * φ x) d.Ω :=
    int s.geom ((continuousOn_const.mul ((grad_cont hf).inner (grad hm.1))).add
      ((s.potential.mul hc).mul (cont hm.1)))
  have hj : IntegrableOn (fun x => a * (f x * φ x)) d.Ω :=
    int s.geom (continuousOn_const.mul (hc.mul (cont hm.1)))
  have he : weak d U h a φ f = fun x => (h^2 * ⟪gradient f x,gradient φ x⟫ +
      Z d U h x * f x * φ x) - a * (f x * φ x) := by
    ext; unfold weak; ring
  rw [he,integral_sub hi hj,integral_const_mul,test_mode s.geom s.pos hm hf]
  exact ⟨Integrable.sub hi hj,sub_self _⟩

lemma energy_test (s : Lower d U c C h) (hm : Mode d h (U h) a φ) :
    IntegrableOn (weak d U h a φ φ) d.Ω ∧ (∫ x in d.Ω, weak d U h a φ φ x) = 0 :=
  weak_test s hm fun x hx => (hm.1.1 x hx).of_le (by decide)

def m (d : Data N) (h : ℝ) (x : E N) := 1 + (d.q x / h)^2
def moment (d : Data N) (h : ℝ) (φ : Field N) (x : E N) :=
  m d h x * (h^2 * ‖gradient φ x‖^2 + φ x^2)

lemma m_reg (hd : Geometry d) (hx : x ∈ d.closed) (h : ℝ) : ContDiffAt ℝ 1 (m d h) x :=
  contDiffAt_const.add (((hd.gap_smooth _ hx).of_le (by simp)).div_const h |>.pow 2)

lemma moment_cont (hd : Geometry d) (h : ℝ) (hf : ClassicalField d φ) :
    ContinuousOn (moment d h φ) d.closed :=
  (show ContinuousOn (m d h) d.closed from fun _ hx =>
    (m_reg hd hx h).continuousAt.continuousWithinAt).mul
      ((continuousOn_const.mul ((grad hf).norm.pow 2)).add ((cont hf).pow 2))

lemma m_ge (d : Data N) (h : ℝ) (x : E N) : 1 ≤ m d h x := le_add_of_nonneg_right (sq_nonneg _)

lemma weight_sq (hh : 0 < h) (d : Data N) (x : E N) : weight d h x ^2 ≤ 2*m d h x := by
  rw [weight,m,← abs_of_pos hh] -- use the nonnegative scale
  have he : |d.q x|/|h| = |d.q x / h| := (abs_div ..).symm
  rw [he,div_pow,sq_abs,← div_pow]
  nlinarith [sq_nonneg (1 - |d.q x/h|),sq_abs (d.q x/h)]

lemma m_deriv (hd : Geometry d) (hh : 0 < h) (hx : x ∈ d.closed) (u : E N) :
    h^2 * fderiv ℝ (m d h) x u = 2 * d.q x * ⟪gradient d.q x,u⟫ := by
  have he := (((hd.gap_smooth _ hx).differentiableAt (by simp)).hasFDerivAt.mul_const h⁻¹).pow 2
  rw [inner_gradient_left]
  unfold m
  simp only [div_eq_mul_inv]
  erw [(he.const_add 1).fderiv]
  simp
  field_simp

end Corner.Virial
