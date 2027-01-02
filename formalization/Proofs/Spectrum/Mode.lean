module
public import Proofs.Profiles

/-! Classical normal modes and their Cauchy data. -/
@[expose] public noncomputable section
namespace Tangential
open Set MeasureTheory Filter
open scoped Topology ContDiff

structure Confines (V : Line) : Prop where
  hc : Continuous V
  even : ∀ t, V (-t) = V t
  lower : ∃ d, ∀ t : ℝ, |t| ≤ 2 * V t + d

lemma IsUpper.confines {V : Line} (h : IsUpper V) : Confines V :=
  ⟨h.continuous,h.even,0,fun t => by linarith [h.above t,abs_nonneg t]⟩

lemma LineDeficit.confines {V w : Line} (h : LineDeficit V w) (hV : IsUpper V) :
    Confines (V-w) := by
  obtain ⟨B,hB⟩ := h.bd
  refine ⟨hV.continuous.sub h.diff.continuous,fun t => by simp [hV.even,h.even hV],
    2*B,fun t => ?_⟩
  rw [Pi.sub_apply]
  linarith [hB t,hV.above t,abs_nonneg t]

lemma linear_lip {P : Line} (hP : Continuous P) :
    LocalLipTime (fun t x => (x.2,P t*x.1)) := by
  refine ⟨fun x => continuous_const.prodMk (hP.mul continuous_const),fun R => ?_⟩
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hP.continuousOn (s := Icc (-|R|) |R|))
  refine ⟨⟨1+|C|,by positivity⟩,fun t ht => LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  change dist (x.2,P t*x.1) (y.2,P t*y.1) ≤ (1+|C|) * dist x y
  rw [Prod.dist_eq,Prod.dist_eq,Real.dist_eq,Real.dist_eq,Real.dist_eq,← mul_sub,abs_mul]
  have hp : |P t| ≤ |C| := (hC t ht).trans (le_abs_self _)
  exact max_le ((le_max_right _ _).trans (le_mul_of_one_le_left
    ((abs_nonneg _).trans (le_max_right _ _)) (by simp)))
    (mul_le_mul (by linarith) (le_max_left _ _) (abs_nonneg _) (by positivity))

lemma linear_Cauchy {P f g : Line} (hP : Continuous P)
    (hf : ∀ t, HasDerivAt f (g t) t) (hg : ∀ t, HasDerivAt g (P t * f t) t)
    {s : ℝ} (h1 : f s = 0) (h2 : g s = 0) : f = 0 := by
  have he := (linear_lip hP).unique (x := fun t => (f t,g t)) (y := fun _ => (0,0))
    ordConnected_univ (fun t _ => (hf t).prodMk (hg t))
    (fun t _ => by simpa using! (hasDerivAt_const t ((0,0) : Pt)))
    (mem_univ s) (Prod.ext h1 h2)
  exact funext fun t => congrArg Prod.fst (he (mem_univ t))

namespace LineMode
variable {V f g : Line} {a : ℝ} (h : LineMode V a f)
include h

lemma du (t : ℝ) : HasDerivAt f (deriv f t) t :=
  (h.1.differentiable (by decide) t).hasDerivAt

lemma dd (t : ℝ) : HasDerivAt (deriv f) ((2*V t-a)*f t) t := by
  have hd := (show ContDiff ℝ (1+1) f from h.1).deriv'.differentiable (by decide)
  rw [← show deriv (deriv f) t = (2*V t-a)*f t by nlinarith [h.2.2.2 t]]
  exact (hd t).hasDerivAt

lemma ne : f ≠ 0 := by
  intro he
  have h1 := h.2.2.1
  simp [he] at h1

lemma simple_zero (hV : Confines V) {s : ℝ} (hs : f s = 0) : deriv f s ≠ 0 := by
  intro hd
  exact h.ne (linear_Cauchy ((continuous_const.mul hV.hc).sub continuous_const)
    h.du h.dd hs hd)

lemma match_Cauchy (hV : Confines V) (hg : LineMode V a g)
    {s c : ℝ} (hs : f s = c * g s) (hd : deriv f s = c * deriv g s) : f = c • g := by
  have he : f - c • g = 0 := by
    refine linear_Cauchy (P := fun t => 2*V t-a) (g := deriv f - c • deriv g)
      ((continuous_const.mul hV.hc).sub continuous_const)
      (fun t => (h.du t).sub ((hg.du t).const_mul c)) ?_
      (sub_eq_zero.mpr hs) (sub_eq_zero.mpr hd)
    intro t
    convert (h.dd t).sub ((hg.dd t).const_mul c) using 1
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  exact sub_eq_zero.mp he

lemma neg : LineMode V a (-f) := by
  refine ⟨h.1.neg,h.2.1.neg,by simpa using h.2.2.1,fun t => ?_⟩
  rw [show deriv (-f) = -deriv f from funext fun s => (h.du s).neg.deriv,
    (h.dd t).neg.deriv,Pi.neg_apply]
  ring

lemma reflect_deriv : deriv (fun t : ℝ => f (-t)) = fun t => -deriv f (-t) := by
  funext t
  simpa [Function.comp_def] using ((h.du (-t)).comp t (hasDerivAt_id' t).neg).deriv

lemma reflect (hV : Confines V) : LineMode V a (fun t => f (-t)) := by
  refine ⟨h.1.comp contDiff_id.neg,h.2.1.comp_measurePreserving (Measure.measurePreserving_neg _),
    ?_,fun t => ?_⟩
  · have h1 := integral_neg_eq_self (μ := (volume : Measure ℝ)) (fun s => f s ^ 2)
    exact h.2.2.1.trans_eq h1.symm
  · rw [h.reflect_deriv]
    have hh : deriv (fun t : ℝ => -deriv f (-t)) t = (2*V t-a)*f (-t) := by
      simpa [Function.comp_def,hV.even] using!
        (((h.dd (-t)).comp t (hasDerivAt_id' t).neg).neg).deriv
    rw [hh]; ring

end LineMode
end Tangential

