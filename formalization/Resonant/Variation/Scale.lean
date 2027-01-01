module
public import Resonant.Variation.Select

/-! The same real scale is used in the split identity, the
two-root identity, the asymptotic normalization, and every variation. -/
@[expose] public noncomputable section
namespace Corner.Variation
open MeasureTheory Set Filter Topology Metric
open scoped ContDiff NNReal Real ComplexConjugate
set_option autoImplicit false
variable {f : ℂ → ℂ} {x : ℂ} {r R : ℝ}
variable {t a d h C : ℝ} {g : ℝ → ℂ} {F : ℝ → ℂ → ℂ}
variable {I : Set ℝ} {m : Line}
variable {ι : Type} {H : ℕ → ℝ} {S : ℕ → Set ℝ} {p b P₀ : ℝ}
    {μ : ℕ → ι → VarLevel} {M : ℕ → ι → VarMinimum}

def realScale (F : ℝ → ℂ → ℂ) (m : Line) (t : ℝ) :=
  ((factor F m t).re ^ 2)⁻¹

lemma near_pos (h : ‖x - 1‖ < 1/2) : 1/2 < x.re := by
  have h' := (Complex.abs_re_le_norm _).trans_lt h
  rw [Complex.sub_re,Complex.one_re] at h'
  linarith [(abs_lt.mp h').1]

lemma near_bound (h : ‖x - 1‖ < 1/2) : x ≠ 0 ∧ ‖x⁻¹‖ ≤ 2 := by
  have h' := (near_pos h).trans_le ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  refine ⟨norm_pos_iff.mp (by linarith),?_⟩
  rw [norm_inv]
  exact (inv_anti₀ (by norm_num : (0:ℝ)<1/2) h'.le).trans_eq (by norm_num)

lemma close_scale {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ z : ℂ, ‖z - 1‖ < δ → |(z.re^2)⁻¹ - 1| ≤ ε := by
  have hc : ContinuousAt (fun z : ℂ => (z.re^2)⁻¹) 1 :=
    (Complex.continuous_re.continuousAt.pow 2).inv₀ (by simp)
  obtain ⟨δ,hd,h⟩ := Metric.continuousAt_iff.mp hc ε hε
  exact ⟨δ,hd,fun z hz => le_of_lt (by simpa [Real.dist_eq] using h (x := z) (by rwa [dist_eq_norm_sub]))⟩

namespace Window
variable (w : Window F m I r R)
include w

lemma small' (ht : t ∈ I) : |m t| < R^2/2 :=
  (w.small _ ht).trans (by nlinarith [w.lt,w.pos])

lemma identity (ht : t ∈ I) : Complex.ofReal (factor F m t).re = factor F m t := by
  have hr := w.pos.trans w.lt
  have hv : ‖-(m t : ℂ)‖ < R^2 := by
    simpa using (w.small' ht).trans (half_lt_self (sq_pos_of_pos hr))
  have h := (real_at (w.disk _ ht) hr).odd.sym _ hv
  apply Complex.conj_eq_iff_re.mp
  rw [← Complex.star_def,factor,← h]
  simp

lemma scale_cast (ht : t ∈ I) :
    Complex.ofReal (realScale F m t) = (factor F m t)⁻¹ * (factor F m t)⁻¹ := by
  rw [realScale,Complex.ofReal_inv,Complex.ofReal_pow,w.identity ht,← inv_pow,sq]

lemma scale_smooth (ht : t ∈ I) (hs : ‖factor F m t - 1‖ < 1/2) :
    ContDiffAt ℝ ∞ (realScale F m) t := by
  have h : 0 < (factor F m t).re := by linarith [near_pos hs]
  have hr : ContDiffAt ℝ ∞ (fun t => (factor F m t).re) t :=
    Complex.reCLM.contDiff.contDiffAt.comp t (w.smooth ht)
  exact (hr.pow 2).inv (by positivity : (factor F m t).re ^ 2 ≠ 0)

lemma result (ht : t ∈ I) (hs : ‖factor F m t - 1‖ < 1/2) :
    SplitScale F m (realScale F m) t R := by
  have h : 0 < (factor F m t).re := by linarith [near_pos hs]
  have p := real_at (w.disk t ht) (w.pos.trans w.lt)
  have he : Complex.ofReal (realScale F m t) * (factor F m t)^2 = 1 := by
    rw [w.scale_cast ht]
    have h' := (near_bound hs).1
    field_simp
  refine ⟨w.scale_smooth ht hs,by unfold realScale; positivity,w.small' ht,
    oddQ (F t),evenQ (F t),
    fun v hv => ⟨p.odd.hol _ hv,p.even.hol _ hv,p.odd.sym _ hv,p.even.sym _ hv⟩,
    fun Y _ => split (w.disk t ht).2.1 Y,h,he,?_⟩
  intro hm
  let y : ℂ := Real.sqrt (-m t)
  have hy : y^2 = -(m t : ℂ) := by
    rw [show y = Complex.ofReal (Real.sqrt (-m t)) from rfl,← Complex.ofReal_pow,
      Real.sq_sqrt (by linarith),Complex.ofReal_neg]
  change (F t y - F t (-y))^2 = _
  rw [odd_diff (w.disk t ht).2.1 y,hy,mul_pow,mul_pow,hy]
  push_cast
  have hs' : Complex.ofReal (realScale F m t) ≠ 0 := by
    exact left_ne_zero_of_mul (by rw [he]; norm_num)
  apply (eq_div_iff hs').mpr
  unfold factor at he
  linear_combination -16 * (m t : ℂ) * he

lemma iter_scale (hs : ∀ t ∈ I, ‖factor F m t - 1‖ < 1/2) (k) (ht : t ∈ I) :
    iteratedDeriv k (fun t => (factor F m t)⁻¹ * (factor F m t)⁻¹) t =
      Complex.ofReal (iteratedDeriv k (realScale F m) t) := by
  refine Eq.trans ?_ (cast_iter w.op (fun u hu => w.scale_smooth hu (hs u hu)) k ht)
  apply EventuallyEq.iteratedDeriv_eq
  filter_upwards [w.op.mem_nhds ht] with u hu
  exact (w.scale_cast hu).symm

end Window
end Corner.Variation
