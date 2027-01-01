module
public import Resonant.Inverse.Graph
public import TauCeti.MeasureTheory.Integral.Exp.Decay

/-! Exponential and polynomial weights for the ODE. -/
@[expose] public noncomputable section
namespace Corner
open MeasureTheory Filter Topology Set
open scoped ContDiff
set_option autoImplicit false
variable {f g : Line}

namespace PolynomialGrowth

lemma bounded {C : ℝ} (hc : 0 < C) (h : ∀ x, |f x| ≤ C) : PolynomialGrowth f :=
  ⟨C,hc,0,by simpa⟩

lemma const (c : ℝ) : PolynomialGrowth (fun _ => c) :=
  bounded (show 0 < |c|+1 by positivity) (fun _ => by linarith)

lemma identity : PolynomialGrowth id := by
  exact ⟨1,one_pos,1,fun x => by simp⟩

lemma add (hf : PolynomialGrowth f) (hg : PolynomialGrowth g) : PolynomialGrowth (f+g) := by
  obtain ⟨C,hC,m,hm⟩ := hf
  obtain ⟨D,hD,n,hn⟩ := hg
  refine ⟨C+D,by positivity,m+n,fun x => ?_⟩
  have hx : 1 ≤ 1 + |x| := le_add_of_nonneg_right (abs_nonneg x)
  rw [Pi.add_apply,add_mul]
  refine (abs_add_le _ _).trans (add_le_add ((hm x).trans ?_) ((hn x).trans ?_)) <;>
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by omega)) (by positivity)

lemma mul (hf : PolynomialGrowth f) (hg : PolynomialGrowth g) : PolynomialGrowth (f*g) := by
  obtain ⟨C,hC,m,hm⟩ := hf
  obtain ⟨D,hD,n,hn⟩ := hg
  refine ⟨C*D,by positivity,m+n,fun x => ?_⟩
  rw [Pi.mul_apply,abs_mul,pow_add,mul_mul_mul_comm C D]
  exact mul_le_mul (hm x) (hn x) (abs_nonneg _) (by positivity)

lemma power (hf : PolynomialGrowth f) (n : ℕ) : PolynomialGrowth (fun t => f t ^ n) := by
  induction n with
  | zero => simpa using const 1
  | succ n ih =>
    simp only [pow_succ]
    exact ih.mul hf

lemma coord_pow (n : ℕ) : PolynomialGrowth (fun t => t ^ n) := identity.power n

end PolynomialGrowth

lemma Matched.growth (h : Matched f) : PolynomialGrowth f := by
  obtain ⟨B,hB,hb⟩ := h.2.2
  refine ⟨B+1,by positivity,1,fun t => ?_⟩
  have hu := abs_le.mp (hb t)
  rw [pow_one,abs_le]
  constructor <;> nlinarith [hu.1,hu.2,abs_nonneg t]

namespace Decay

def Exponential (f : Line) := Fast f ∧ Fast (fun t => f (-t))

lemma Fast.lim (h : Fast f) : Tendsto f atTop (𝓝 0) := by
  obtain ⟨C,_,hc⟩ := h 1 one_pos
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_
    (by simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C) :
      Tendsto (fun t => C * Real.exp (-t)) atTop (𝓝 0))
  simpa only [Real.norm_eq_abs,neg_mul,one_mul] using hc

lemma Fast.congr (h : Fast f) (e : f =ᶠ[atTop] g) : Fast g := by
  intro b hb
  obtain ⟨C,hC,hc⟩ := h b hb
  refine ⟨C,hC,?_⟩
  filter_upwards [hc,e] with x hx he
  rwa [← he]

lemma Fast.grow (hf : Fast f) (hg : PolynomialGrowth g) : Fast (fun t => f t * g t) := by
  obtain ⟨C,hC,n,hn⟩ := hg
  have h : ∀ n : ℕ, Fast (fun t => (1+t)^n * f t) := by
    intro k
    induction k with
    | zero => simpa using hf
    | succ k ih =>
      exact (ih.add ih.coord).congr (Eventually.of_forall fun t => by
        simp only [Pi.add_apply,pow_succ]; ring)
  intro b hb
  obtain ⟨D,hD,hd⟩ := h n b hb
  refine ⟨C*D,by positivity,?_⟩
  filter_upwards [hd,eventually_ge_atTop (0 : ℝ)] with t ht ht'
  have he := hn t
  rw [abs_of_nonneg ht'] at he
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (1+t)^n)] at ht
  rw [abs_mul,mul_assoc]
  exact (mul_le_mul_of_nonneg_left he (abs_nonneg _)).trans
    ((show |f t| * (C*(1+t)^n) = C*((1+t)^n * |f t|) by ring).trans_le
      (mul_le_mul_of_nonneg_left ht hC.le))

lemma Exponential.add (hf : Exponential f) (hg : Exponential g) : Exponential (f+g) :=
  ⟨hf.1.add hg.1,hf.2.add hg.2⟩

lemma Exponential.mul (hf : Exponential f) (hg : Exponential g) :
    Exponential (fun t => f t * g t) := ⟨hf.1.mul hg.1,hf.2.mul hg.2⟩

lemma Exponential.coeff (hf : Exponential f) (r : ℝ) :
    Exponential (fun t => r*f t) := ⟨hf.1.const_mul r,hf.2.const_mul r⟩

lemma Exponential.neg (hf : Exponential f) : Exponential (-f) := by
  simpa only [neg_one_mul,Pi.neg_def] using hf.coeff (-1)

lemma Exponential.sub (hf : Exponential f) (hg : Exponential g) : Exponential (f-g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

lemma Exponential.grow (hf : Exponential f) (hg : PolynomialGrowth g) :
    Exponential (fun t => f t * g t) := by
  refine ⟨hf.1.grow hg,hf.2.grow (g := fun x => g (-x)) ?_⟩
  obtain ⟨C,hC,n,hn⟩ := hg
  exact ⟨C,hC,n,fun x => by simpa using hn (-x)⟩

lemma Exponential.swap (hf : Exponential f) (hg : PolynomialGrowth g) :
    Exponential (fun t => g t * f t) := by
  simp_rw [mul_comm (g _)]
  exact hf.grow hg

lemma Exponential.pow (hf : Exponential f) {n : ℕ} (hn : 0 < n) :
    Exponential (fun t => f t ^ n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · subst n; simpa using hf
    · simp_rw [pow_succ]; exact (ih (by omega)).mul hf

lemma Exponential.bound (hf : Exponential f) (hc : Continuous f) (b : ℝ) (hb : 0 < b) :
    ∃ C > 0, ∀ t, |f t| ≤ C * Real.exp (-(b*|t|)) := by
  obtain ⟨P,hP,hp⟩ := hf.1 b hb
  obtain ⟨M,hM,hm⟩ := hf.2 b hb
  obtain ⟨R,hR⟩ := eventually_atTop.1 (hp.and hm)
  have hs : Continuous (fun t => |f t| / Real.exp (-(b*|t|))) :=
    hc.abs.div (Real.continuous_exp.comp (continuous_const.mul continuous_id.abs).neg) (fun _ => (Real.exp_pos _).ne')
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hs.continuousOn (s := Icc (-|R|) |R|))
  refine ⟨max D (max P M), hP.trans_le ((le_max_left _ _).trans (le_max_right _ _)), fun t => ?_⟩
  by_cases h : |t| ≤ |R|
  · apply (div_le_iff₀ (Real.exp_pos _)).mp
    exact (le_abs_self _).trans ((hD t (abs_le.mp h)).trans (le_max_left _ _))
  have hr : R ≤ |t| := (le_abs_self R).trans (le_of_not_ge h)
  rw [← neg_mul]
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht] at hr ⊢
    exact (hR t hr).1.trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (Real.exp_pos _).le)
  · rw [abs_of_nonpos ht] at hr ⊢
    have h' := (hR (-t) hr).2
    simp only [neg_neg] at h'
    exact h'.trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) (Real.exp_pos _).le)

lemma Exponential.int (hf : Exponential f) (hc : Continuous f) : Integrable f := by
  obtain ⟨C,_,hC⟩ := hf.bound hc 1 one_pos
  exact ((TauCeti.integrable_exp_neg_mul_abs one_pos).const_mul C).mono'
    hc.aestronglyMeasurable (Eventually.of_forall fun t => hC t)

lemma Exponential.mem (hf : Exponential f) (hc : Continuous f) : MemLp f 2 volume :=
  (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
    ((hf.pow (by decide : 0 < 2)).int (hc.pow 2))

lemma Exponential.limits (hf : Exponential f) :
    Tendsto f atBot (𝓝 0) ∧ Tendsto f atTop (𝓝 0) := by
  refine ⟨?_,hf.1.lim⟩
  simpa only [Function.comp_def,neg_neg] using hf.2.lim.comp tendsto_neg_atBot_atTop

lemma Exponential.bounded (hf : Exponential f) (hc : Continuous f) :
    ∃ C > 0, ∀ x, |f x| ≤ C := by
  obtain ⟨C,hC,hh⟩ := hf.bound hc 1 one_pos
  exact ⟨C,hC,fun x => (hh _).trans (mul_le_of_le_one_right hC.le
    (Real.exp_le_one_iff.mpr (by simp)))⟩

end Decay

lemma Tail.exponential (h : Tail f) (n : ℕ) : Decay.Exponential (iteratedDeriv n f) := by
  constructor
  · intro b hb
    obtain ⟨C,hC,R,hR,hc⟩ := h n b hb
    refine ⟨C,hC,?_⟩
    filter_upwards [eventually_gt_atTop R] with t ht
    simpa only [abs_of_pos (hR.trans ht)] using hc t (by rwa [abs_of_pos (hR.trans ht)])
  · intro b hb
    obtain ⟨C,hC,R,hR,hc⟩ := h n b hb
    refine ⟨C,hC,?_⟩
    filter_upwards [eventually_gt_atTop R] with t ht
    simpa only [abs_neg,abs_of_pos (hR.trans ht)] using hc (-t) (by
      rwa [abs_neg,abs_of_pos (hR.trans ht)])

lemma Tail.value (h : Tail f) : Decay.Exponential f := by simpa using h.exponential 0

lemma Tail.slope (h : Tail f) : Decay.Exponential (deriv f) := by simpa using h.exponential 1

end Corner
