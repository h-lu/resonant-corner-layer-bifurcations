module
public import Resonant.SliceForm.Compare

@[expose] public noncomputable section
namespace Corner.SliceForm
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 470000
variable {V f g w φ : Line} {v : Normal} {r s t a b c h q M L R δ ε γ : ℝ}
  {n : ℕ} {j : LineJet}
open Physical Outside Compression Velocity
variable {N : ℕ} {d : Data N} {D : Set (E N)} {x y : E N} {T : Collar d}
  {u ψ : Field N} {U : Family N} {χ η : Line} {B C A c₀ l : ℝ}
variable {ρ : ℝ} {k : Line}
open NormalGap
variable {W : Coeff N} {P Q : Line} {K H : ℝ}
open RayForm
variable {z e ξ ζ : E N} {p m b₀ : Field N} {F G : E N → Line}
variable {X Y Z : ℝ → E N} {S : Line}

def weighted (d : Data N) (y : E N) (p : Field N) (r : ℝ) :=
  jac d y r * p (d.atR y r)

def slice (d : Data N) (y : E N) (p : Field N) := ∫ r in window d, weighted d y p r

lemma weighted_cont (hd : Geometry d) (hy : y ∈ d.surface) (hp : ContinuousOn p d.closed) :
    ContinuousOn (weighted d y p) (window d) :=
  (Tube.jac_cont d y).continuousOn.mul (radial_cont hd hy hp)

lemma moment_lower (d : Data N) (h : ℝ) (ψ : Field N) (x : E N) :
    h^2 * ‖gradient ψ x‖^2 + ψ x ^ 2 ≤ Virial.moment d h ψ x :=
  le_mul_of_one_le_left (by positivity) (Virial.m_ge ..)

lemma moment_pos (d : Data N) (h : ℝ) (ψ : Field N) (x : E N) :
    0 ≤ Virial.moment d h ψ x :=
  le_trans (by positivity) (moment_lower d h ψ x)

lemma moment_gradient (hh : 0 < h) (d : Data N) (ψ : Field N) (x : E N) :
    d.q x ^ 2 * ‖gradient ψ x‖ ^ 2 ≤ Virial.moment d h ψ x := by
  have he : d.q x ^ 2 * ‖gradient ψ x‖ ^ 2 =
      (d.q x / h)^2 * (h^2 * ‖gradient ψ x‖ ^ 2) := by field_simp
  rw [he,Virial.moment,Virial.m]
  exact mul_le_mul (le_add_of_nonneg_left zero_le_one) (le_add_of_nonneg_right (sq_nonneg _))
    (by positivity) (by positivity)

lemma moment_near (hd : Geometry d) (hc : Virial.Bounds T C) (hy : y ∈ d.surface)
    (hr : r ∈ window d) (hh : 0 < h) :
    r^2 * ‖gradient ψ (d.atR y r)‖^2 ≤ C^2 * Virial.moment d h ψ (d.atR y r) := by
  have he := hc.near _ (RefBuild.at_band hd T hy (abs_le.mpr hr))
  rw [(T.inverse _ hy _ (short T hr)).1] at he
  have hi := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs,mul_pow,sq_abs] at hi
  exact (mul_le_mul_of_nonneg_right hi (sq_nonneg _)).trans
    ((mul_assoc ..).le.trans (mul_le_mul_of_nonneg_left (moment_gradient hh d ψ _) (sq_nonneg _)))

lemma mass_le (hd : Geometry d) (hy : y ∈ d.surface) (hψ : ClassicalField d ψ) (h : ℝ) :
    mass d y (trace d y ψ) ≤ slice d y (Virial.moment d h ψ) := by
  apply win_mono ((Tube.jac_cont d y).continuousOn.mul ((trace_local hd hy hψ).cont.pow 2))
    (weighted_cont hd hy (Virial.moment_cont hd h hψ))
  intro r hr
  exact mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_left (by positivity)).trans (moment_lower ..)) (jac_pos hd hy hr).le

lemma field_square (hd : Geometry d) (hy : y ∈ d.surface) (hr : r ∈ window d) :
    ‖field d h y ψ r‖^2 = jac d y r * (h^2 * ‖flat d y ψ r‖^2) := by
  rw [field,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,mul_pow,half_sq hd hy hr]
  ring

lemma size_le (hd : Geometry d) (hb : MetricBound T B) (hy : y ∈ d.surface)
    (hψ : ClassicalField d ψ) (h : ℝ) :
    size d (field d h y ψ) ≤ (1+B*d.r₀)^2 * slice d y (Virial.moment d h ψ) := by
  rw [size,slice,← integral_const_mul]
  apply win_mono ((field_cont hd hy hψ).norm.pow 2)
    (continuousOn_const.mul (weighted_cont hd hy (Virial.moment_cont hd h hψ)))
  intro r hr
  have he := pow_le_pow_left₀ (norm_nonneg _) (forward_bound hd hb hy hψ hr) 2
  rw [mul_pow] at he
  simp only [Pi.pow_apply,Pi.mul_apply,field_square hd hy hr,weighted]
  have hj := jac_pos hd hy hr
  calc
    _ ≤ jac d y r * (h^2 * ((1+B*d.r₀)^2 * ‖gradient ψ (d.atR y r)‖^2)) := by gcongr
    _ = (1+B*d.r₀)^2 * (jac d y r * (h^2 * ‖gradient ψ (d.atR y r)‖^2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right (sq_nonneg _)).trans (moment_lower ..)) hj.le) (sq_nonneg _)


end Corner.SliceForm
