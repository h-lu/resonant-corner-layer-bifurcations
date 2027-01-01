module
public import Resonant.ShapePair.Trace

@[expose] public noncomputable section
namespace Corner.PairResolvent
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 500000
variable {S : Scale} {P Q : Problem S} {R : Resolution P}
  {u w y f g : graph S.A} {A B T : Op S} {k i j n m : ℕ}
  {a b c h s t C K r δ ρ ε γ : ℝ} {M : Cylinder} {v : Normal} {L : Levels}
  {p q : Strip.Plane} {l : ℤ} {σ : Bool} {z ξ : ℂ} {e : Meridian.H}
open PairContour (form)
variable {d E α β : ℝ}

def Gap (R : Resolution P) (z : ℂ) (δ : ℝ) :=
  ∀ k, δ ≤ ‖(R.val k:ℂ) - z‖

lemma Gap.inv (hg : Gap R z δ) (hd : 0 < δ) : (form P.T z).IsInvertible :=
  PairContour.inverse R fun i => sub_ne_zero.mp (norm_pos_iff.mp (hd.trans_le (hg i)))

lemma Gap.conj (hg : Gap R z δ) : Gap R (star z) δ := by
  intro i
  simpa only [map_sub,Complex.star_def,Complex.conj_ofReal] using
    (hg i).trans_eq (Complex.norm_conj ((R.val i:ℂ)-z)).symm

lemma Gap.on_base (hg : Gap R z δ) (hd : 0 < δ) (he : form P.T z u = dual S e) :
    ‖J S.A u‖ ≤ δ⁻¹ * ‖e‖ := by
  rw [le_inv_mul_iff₀ hd]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow]
  apply hasSum_le _ ((sq_sum R.basis (J S.A u)).mul_left (δ^2)) (sq_sum R.basis e)
  intro i
  have hf := PairContour.left R i z u
  rw [he,dual_pair,R.image] at hf
  rw [hf,norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd.le (hg i) 2) (sq_nonneg _)

def Lower (T : Op S) (α β : ℝ) :=
  ∀ u, α*‖u‖^2 ≤ (⟪u,T u⟫_ℂ).re + β*‖J S.A u‖^2

lemma Lower.shift (hl : Lower T α β) (z : ℂ) (u : graph S.A) :
    α*‖u‖^2 ≤ ‖u‖*‖form T z u‖ + (|β|+‖z‖)*‖J S.A u‖^2 := by
  have he := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) u (form T z u))
  rw [PairContour.form_pair,inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero] at he
  linarith only [he,hl u,mul_le_mul_of_nonneg_right (le_abs_self β) (sq_nonneg ‖J S.A u‖),
    mul_le_mul_of_nonneg_right (Complex.re_le_norm z) (sq_nonneg ‖J S.A u‖)]

def factor (α b d : ℝ) := 1 + α⁻¹ * (1+b*d^2)

lemma positive (ha : 0 < α) (hb : 0 ≤ b) : 0 < factor α b d := by unfold factor; positivity

lemma quadratic (ha : 0 < α) (hb : 0 ≤ b) (hy : 0 ≤ t) (hs : 0 ≤ s) (hw : s ≤ d*t)
    (he : α*r^2 ≤ r*t + b*s^2) : r ≤ factor α b d * t := by
  have hn : 0 ≤ b*d^2 := by positivity
  rw [factor,add_mul,one_mul]
  rcases le_total r t with h|h
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  apply le_add_of_nonneg_of_le hy
  rw [mul_assoc,le_inv_mul_iff₀ ha]
  by_cases hr : r = 0
  · rw [hr,mul_zero]; positivity
  have hp : 0 < r := lt_of_le_of_ne (hy.trans h) (Ne.symm hr)
  apply le_of_mul_le_mul_right _ hp
  have hx := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hw 2) hb
  linarith only [he,hx,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hy) hn]

end Corner.PairResolvent
