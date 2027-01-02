module
public import Resonant.Velocity.Projected
public import Resonant.Virial.Moment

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
open Virial Counting
variable {l : ℝ}
lemma speed_eq (hu : Virial.Control d U c C A h) (hm : Mode d h (U h) l ψ) :
    speedForm d U h ψ = ∫ x in d.Ω, multiplier d U h l x * ψ x ^ 2 := by
  refine setIntegral_congr_fun hu.geom.isOpen.measurableSet ?_
  intro x hx
  dsimp only
  rw [speed_point hu.pos hu.reg hm hx,weak,real_inner_self_eq_norm_sq,multiplier,modifier]
  ring

lemma mult_bound (hu : Virial.Control d U c C A h) (hl : |l| ≤ 1) (hx : x ∈ d.closed) :
    |multiplier d U h l x| ≤ (2*C + 2) * weight d h x := by
  rw [multiplier,add_mul]
  refine (abs_add_le ..).trans (add_le_add (modifier_bound hu hx) ?_)
  rw [abs_mul,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  exact mul_le_mul_of_nonneg_left (hl.trans (Zoom.weight_ge d x hu.pos)) (by norm_num)

lemma moment_dom (hh : 0 < h) (d : Data N) (ψ : Field N) (x : E N) :
    weight d h x ^ 2 * ψ x ^ 2 ≤ 2 * moment d h ψ x := by
  rw [moment,← mul_assoc]
  exact mul_le_mul (weight_sq hh d x) (le_add_of_nonneg_left
    (mul_nonneg (sq_nonneg _) (sq_nonneg _))) (sq_nonneg _)
      (mul_nonneg (by norm_num) (zero_le_one.trans (m_ge d h x)))

lemma second_cont (hd : Geometry d) (hψ : ClassicalField d ψ) (h : ℝ) :
    ContinuousOn (fun x => weight d h x ^ 2 * ψ x ^ 2) d.closed :=
  ((weight_cont hd h).pow 2).mul ((cont hψ).pow 2)

lemma second_le (hd : Geometry d) (hh : 0 < h) (hψ : ClassicalField d ψ) :
    secondMoment d h ψ ≤ 2 * ∫ x in d.Ω, moment d h ψ x := by
  rw [secondMoment,← integral_const_mul]
  exact setIntegral_mono_on (int hd (second_cont hd hψ h))
    ((int hd (moment_cont hd h hψ)).const_mul _) hd.isOpen.measurableSet
    (fun _ _ => moment_dom hh d ψ _)

lemma sub_estimate {z x y r : ℝ} (hh : 0 < h) (hC : 0 ≤ C) (hz : |z| ≤ C * r) :
    |z*x^2 - z*y^2| ≤ C * (h*(r^2*x^2 + r^2*y^2) + h⁻¹ * (x-y)^2) := by
  rw [← mul_sub,show x^2-y^2 = (x-y)*(x+y) by ring,abs_mul]
  refine (mul_le_mul_of_nonneg_right hz (abs_nonneg _)).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC
  rw [abs_mul]
  apply (mul_le_mul_iff_right₀ hh).mp
  have hs := sq_nonneg (h*r*|x+y| - 2*|x-y|)
  simp only [sub_sq,mul_pow,sq_abs] at hs
  have he : h*(h⁻¹*(x-y)^2) = (x-y)^2 := mul_inv_cancel_left₀ hh.ne' _
  have hp := mul_nonneg (sq_nonneg (h*r)) (sq_nonneg (x-y))
  linarith only [hs,he,hp,sq_nonneg (h*r*x),sq_nonneg (h*r*y)]



lemma replace (hu : Virial.Control d U c C A h) (hl : |l| ≤ 1)
    (hm : Mode d h (U h) l ψ) (hg : ClassicalField d g) :
    |speedForm d U h ψ - (∫ x in d.Ω, multiplier d U h l x * g x ^ 2)| ≤
      (2*C+2) * (h*(secondMoment d h ψ + secondMoment d h g) +
        h⁻¹ * Pairing d (ψ-g) (ψ-g)) := by
  have hd := hu.geom
  have hi : IntegrableOn (fun x => multiplier d U h l x * ψ x ^ 2) d.Ω :=
    int hd ((mult_cont hu l).mul ((cont hm.1).pow 2))
  have hj : IntegrableOn (fun x => multiplier d U h l x * g x ^ 2) d.Ω :=
    int hd ((mult_cont hu l).mul ((cont hg).pow 2))
  have h₁ := int hd (second_cont hd hm.1 h)
  have h₂ := int hd (second_cont hd hg h)
  have h₃ : IntegrableOn (fun x => (ψ-g) x * (ψ-g) x) d.Ω :=
    int hd (((cont hm.1).sub (cont hg)).mul ((cont hm.1).sub (cont hg)))
  have h₄ : IntegrableOn (fun x => weight d h x ^ 2 * ψ x ^ 2 + weight d h x ^ 2 * g x ^ 2) d.Ω :=
    Integrable.add h₁ h₂
  have hk := ((h₄.const_mul h).add
    (h₃.const_mul h⁻¹)).const_mul (2*C+2)
  rw [speed_eq hu hm,← integral_sub hi hj,← Real.norm_eq_abs]
  refine le_trans (norm_integral_le_of_norm_le hk ?_) ?_
  · filter_upwards [ae_restrict_mem hd.isOpen.measurableSet] with x hx
    simp only [Pi.sub_apply,Pi.add_apply,Real.norm_eq_abs,← sq]
    exact sub_estimate hu.pos (by have := hu.large; positivity)
      (mult_bound hu hl (subset_closure hx))
  simp only [Pi.add_apply,integral_const_mul,integral_add (h₄.const_mul h)
    (h₃.const_mul h⁻¹),integral_add h₁ h₂,secondMoment,Pairing,le_refl]

lemma replace_le (hu : Virial.Control d U c C A h) (hl : |l| ≤ 1)
    (hm : Mode d h (U h) l ψ) (hg : ClassicalField d g)
    (h₁ : secondMoment d h ψ ≤ M) (h₂ : secondMoment d h g ≤ B)
    (h₃ : Pairing d (ψ-g) (ψ-g) ≤ L * h^2) :
    |speedForm d U h ψ - (∫ x in d.Ω, multiplier d U h l x * g x ^ 2)| ≤
      (2*C+2) * (M+B+L) * h := by
  have hh := hu.pos
  have hp := hu.large
  refine (replace hu hl hm hg).trans ?_
  rw [mul_assoc (2*C+2)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (add_le_add (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hh.le)
    (mul_le_mul_of_nonneg_left h₃ (inv_pos.mpr hh).le)).trans_eq ?_
  field_simp


end Corner.Velocity
