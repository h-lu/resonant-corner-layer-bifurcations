module
public import Resonant.Inverse.Estimates

/-! Classical meaning, uniqueness and symmetry of the shifted line resolvent. -/
public noncomputable section
namespace Corner
open MeasureTheory Filter Topology Set Tangential.LineForm
open scoped ContDiff
set_option autoImplicit false
variable {V f g u w : Line} {b : ℝ}

lemma A_add (V : Line) (hu : ContDiff ℝ 2 u) (hw : ContDiff ℝ 2 w) (s : ℝ) :
    A V (u+w) s = A V u s + A V w s := by
  unfold A
  rw [iteratedDeriv_add (n := 2) hu.contDiffAt hw.contDiffAt,Pi.add_apply]
  ring

lemma A_sub (V : Line) (hu : ContDiff ℝ 2 u) (hw : ContDiff ℝ 2 w) (s : ℝ) :
    A V (u-w) s = A V u s - A V w s := by
  unfold A
  rw [iteratedDeriv_sub (n := 2) hu.contDiffAt hw.contDiffAt,Pi.sub_apply]
  ring

lemma A_coeff (V u : Line) (c s : ℝ) :
    A V (fun x => c*u x) s = c*A V u s := by
  unfold A
  rw [iteratedDeriv_const_mul_field]
  ring

lemma A_reflect (hV : Function.Even V) (u : Line) (s : ℝ) :
    A V (fun x => u (-x)) s = A V u (-s) := by
  unfold A
  rw [iteratedDeriv_comp_neg,smul_eq_mul,hV s]
  ring

lemma normalized_mode (hu : ContDiff ℝ 2 u) (hi : Integrable (fun x => u x^2))
    (he : ∀ t, A V u t = b*u t) (hne : u ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ LineMode V b (fun t => c*u t) := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hne
  have hh : 0 < ∫ t, u t ^ 2 :=
    integral_pos_of_integrable_nonneg_ne_zero (hu.continuous.pow 2) hi
      (fun _ => sq_nonneg _) (pow_ne_zero 2 (show u x ≠ 0 from hx))
  let c := (Real.sqrt (∫ t, u t ^ 2))⁻¹
  refine ⟨c,inv_pos.mpr (Real.sqrt_pos.mpr hh),contDiff_const.mul hu,?_,?_,fun t => ?_⟩
  · simp only [mul_pow]
    exact hi.const_mul _
  · simp only [mul_pow,integral_const_mul,c,inv_pow,Real.sq_sqrt hh.le,inv_mul_cancel₀ hh.ne']
  · rw [A_coeff,he]
    ring

namespace ShiftedSolve

lemma mem (h : ShiftedSolve V f u b) : MemLp u 2 volume :=
  (memLp_two_iff_integrable_sq h.1.continuous.aestronglyMeasurable).mpr h.2.1

lemma second (h : ShiftedSolve V f u b) :
    deriv (deriv u) = fun t => (2*V t+b)*u t - f t := by
  funext t
  have he := h.2.2 t
  simp only [A,iteratedDeriv_succ,iteratedDeriv_zero] at he
  nlinarith

lemma smooth (h : ShiftedSolve V f u b) (hV : ContDiff ℝ ∞ V) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ u := by
  have hd := h.1.differentiable (by decide)
  have hd' := (show ContDiff ℝ (1+1) u from h.1).deriv'.differentiable (by decide)
  have aux (n : ℕ) : ContDiff ℝ n u ∧ ContDiff ℝ n (deriv u) := by
    induction n with
    | zero => simpa only [Nat.cast_zero,contDiff_zero] using And.intro hd.continuous hd'.continuous
    | succ n ih =>
      rw [Nat.cast_succ,contDiff_succ_iff_deriv,contDiff_succ_iff_deriv]
      refine ⟨⟨hd,by simp,ih.2⟩,hd',by simp,?_⟩
      rw [h.second]
      have hVn := contDiff_infty.mp hV n
      exact (((contDiff_const.mul hVn).add contDiff_const).mul ih.1).sub
        (contDiff_infty.mp hf n)
  exact contDiff_infty.mpr fun n => (aux n).1

lemma sub (h : ShiftedSolve V f u b) (h' : ShiftedSolve V g w b) :
    ShiftedSolve V (f-g) (u-w) b := by
  refine ⟨h.1.sub h'.1,(h.mem.sub h'.mem).integrable_sq,fun t => ?_⟩
  rw [A_sub V h.1 h'.1,Pi.sub_apply,Pi.sub_apply]
  linarith [h.2.2 t,h'.2.2 t]

lemma unique (h : ShiftedSolve V f u b) (h' : ShiftedSolve V f w b)
    (hn : ¬ ∃ z, LineMode V (-b) z) : u = w := by
  have hd := h.sub h'
  rw [sub_self] at hd
  by_contra hu
  obtain ⟨c,_,hc⟩ := normalized_mode hd.1 hd.2.1 (V := V) (b := -b)
    (fun t => by rw [neg_mul]; exact add_eq_zero_iff_eq_neg.mp (hd.2.2 t))
    (sub_ne_zero.mpr hu)
  exact hn ⟨_,hc⟩

lemma reflect (h : ShiftedSolve V f u b) (hv : Function.Even V) :
    ShiftedSolve V (fun t => f (-t)) (fun t => u (-t)) b := by
  refine ⟨h.1.comp contDiff_id.neg,?_,fun t => ?_⟩
  · exact (h.mem.comp_measurePreserving (Measure.measurePreserving_neg _)).integrable_sq
  · rw [A_reflect hv]
    exact h.2.2 _

lemma even (h : ShiftedSolve V f u b) (hv : Function.Even V) (hf : Function.Even f)
    (hn : ¬ ∃ z, LineMode V (-b) z) : Function.Even u := by
  have h' := h.reflect hv
  rw [show (fun t => f (-t)) = f from funext hf] at h'
  exact fun t => congrFun (h'.unique h hn) t

end ShiftedSolve

namespace Energy

lemma rep_scalar {W : Weight} (u : graph W) (c : ℝ) :
    rep (c • u) = fun t => c * rep u t := by
  apply ((rep_cont _).ae_eq_iff_eq volume (continuous_const.mul (rep_cont _))).mp
  refine (rep_ae _).symm.trans ?_
  rw [map_smul]
  filter_upwards [Lp.coeFn_smul c (J W u),rep_ae u] with t ht he
  rw [ht,Pi.smul_apply,smul_eq_mul,he,Pi.mul_apply]

lemma rep_bounded {W : Weight} (u : graph W) :
    ∃ C > 0, ∀ t, |rep u t| ≤ C := by
  let c := ‖u‖ + 1
  have hc : 0 < c := by unfold c; positivity
  have hn : ‖c⁻¹ • u‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hc),inv_mul_le_iff₀ hc]
    unfold c
    linarith
  refine ⟨c*2,by positivity,fun t => ?_⟩
  have hh := rep_bound _ hn t
  rwa [rep_scalar,Real.norm_eq_abs,abs_mul,abs_of_pos (inv_pos.mpr hc),inv_mul_le_iff₀ hc] at hh

end Energy

namespace Calibrated
variable {v : Normal} (h : Calibrated v)
include h

lemma lower : Matched v.lower := h.1
lemma upper : Matched v.upper := h.2.1
lemma lower_zero : v.lower 0 < 0 := h.2.2.1
lemma a_pos : 0 < v.a := h.2.2.2.2.1
lemma first : First v.lower (-v.a) := h.2.2.2.2.2.1
lemma mode : LineMode v.lower (-v.a) v.φ := h.2.2.2.2.2.2.1
lemma pos : ∀ t, 0 < v.φ t := h.2.2.2.2.2.2.2
lemma tail : Tail v.φ := h.mode.tail h.lower
lemma smooth : ContDiff ℝ ∞ v.φ := h.mode.smooth h.lower

lemma even : Function.Even v.φ := by
  obtain ⟨c,he⟩ := (h.mode.transfer.reflect h.lower.confines).simple h.lower.confines h.mode.transfer
  have hc := congrFun he 0
  simp only [neg_zero,Pi.smul_apply,smul_eq_mul] at hc
  have he' : c = 1 := mul_right_cancel₀ (h.pos 0).ne' (by rw [one_mul]; exact hc.symm)
  rw [he',one_smul] at he
  exact fun t => congrFun he t

lemma no_level {t : ℝ} (ht : 0 ≤ t) (hne : t ≠ 1) :
    ¬ ∃ u, LineMode v.lower (-(t*v.a)) u := by
  obtain ⟨c,hc,_,hgap⟩ := h.laws.2.2.2.2.2.2.2
  rintro ⟨u,hu⟩
  have hh : -(t*v.a) ≠ -v.a := fun he =>
    hne (mul_right_cancel₀ h.a_pos.ne' (by rw [one_mul]; exact neg_injective he))
  exact (not_le.mpr ((neg_nonpos.mpr (mul_nonneg ht h.a_pos.le)).trans_lt hc)) (hgap _ u hu hh)

lemma no_zero : ¬ ∃ u, LineMode v.lower (-0) u := by
  simpa using h.no_level (t := 0) le_rfl (by norm_num)

end Calibrated
end Corner
