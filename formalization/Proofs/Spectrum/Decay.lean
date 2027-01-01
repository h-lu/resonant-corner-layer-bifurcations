module
public import Proofs.Spectrum.Mode

/-! Square integrability and eventual convexity of the square imply
vanishing of both Cauchy data at both ends. -/
public noncomputable section
namespace Tangential
open MeasureTheory Filter Set
open scoped Topology

lemma small_on_tail {f : Line} (hi : Integrable f) (T : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ x, T ≤ x ∧ f x < ε := by
  by_contra! hc
  have h : IntegrableOn (fun _ => ε) (Ici T) := by
    refine Integrable.mono' hi.integrableOn aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    rw [Real.norm_eq_abs,abs_of_pos he]
    exact hc t ht
  simp [integrableOn_const_iff,Real.volume_Ici,he.ne'] at h

lemma integrable_convex_tail {f g : Line} {T : ℝ} (hf : ∀ t, 0 ≤ f t)
    (hi : Integrable f) (hd : ∀ t, HasDerivAt f (g t) t) (hm : MonotoneOn g (Ici T)) :
    AntitoneOn f (Ici T) ∧ Tendsto f atTop (𝓝 0) := by
  have hn : ∀ s, T ≤ s → g s ≤ 0 := by
    intro s hs
    by_contra! h
    obtain ⟨t,ht,he⟩ := small_on_tail hi (s+1) h
    obtain ⟨c,hc,hc'⟩ := mv_step (v := g) (fun z _ => hd z) (show s < t by linarith)
    have hh := hm hs (hs.trans hc.1.le) hc.1.le
    nlinarith [hf s,mul_le_mul_of_nonneg_left hh (show 0 ≤ t-s by linarith)]
  have ha : AntitoneOn f (Ici T) := by
    intro s hs t ht hst
    rcases hst.eq_or_lt with rfl|hst
    · exact le_rfl
    obtain ⟨c,hc,he⟩ := mv_step (v := g) (fun z _ => hd z) hst
    exact sub_nonpos.mp (he.le.trans (mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr hst.le) (hn _ ((mem_Ici.mp hs).trans hc.1.le))))
  refine ⟨ha,tendsto_order.mpr ⟨fun _ h => Eventually.of_forall fun t => h.trans_le (hf t),?_⟩⟩
  intro ε he
  obtain ⟨x,hx,hh⟩ := small_on_tail hi T he
  exact (eventually_ge_atTop x).mono fun t ht => (ha hx (hx.trans ht) ht).trans_lt hh

namespace LineMode
variable {V f : Line} {a : ℝ} (h : LineMode V a f) (hV : Confines V)
include h

lemma convex_sq {T : ℝ} (hp : ∀ t, T ≤ t → a ≤ 2*V t) :
    AntitoneOn (fun x => f x ^ 2) (Ici T) ∧ Tendsto f atTop (𝓝 0) := by
  let g := fun x => 2 * f x * deriv f x
  have hd (t : ℝ) : HasDerivAt (fun x => f x ^ 2) (g t) t := by
    simpa [g] using! (h.du t).pow 2
  have hd' (t : ℝ) : HasDerivAt g
      (2*deriv f t*deriv f t + 2*f t*((2*V t-a)*f t)) t :=
    ((h.du t).const_mul 2).mul (h.dd t)
  have hm : MonotoneOn g (Ici T) := by
    have diff : Differentiable ℝ g := fun t => (hd' t).differentiableAt
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) diff.continuous.continuousOn
      diff.differentiableOn fun t ht => ?_
    rw [(hd' _).deriv]
    nlinarith [mul_nonneg (sub_nonneg.mpr (hp t (interior_subset ht))) (sq_nonneg (f t)),
      sq_nonneg (deriv f t)]
  obtain ⟨ha,hl⟩ := integrable_convex_tail (fun t => sq_nonneg (f t)) h.2.1.integrable_sq hd hm
  refine ⟨ha,tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
  simpa [Real.sqrt_sq_eq_abs] using hl.sqrt

include hV

lemma no_zero_tail {T : ℝ} (hp : ∀ t, T ≤ t → a ≤ 2*V t) {x : ℝ} (hx : T ≤ x) :
    f x ≠ 0 := by
  intro hz
  have he : ∀ t, x ≤ t → f t = 0 := by
    intro t ht
    have hh : f t ^ 2 ≤ f x ^ 2 := (h.convex_sq hp).1 hx (hx.trans ht) ht
    nlinarith
  have heq : f =ᶠ[𝓝 (x+1)] (fun _ => 0) :=
    (eventually_gt_nhds (by linarith : x < x+1)).mono fun _ hh => he _ hh.le
  exact h.simple_zero hV (he (x+1) (by linarith))
    (by rw [heq.deriv_eq,deriv_const])

omit hV in
lemma positive_deriv_limit {T : ℝ} (hp : ∀ t, T ≤ t → a ≤ 2*V t)
    (hpos : ∀ t, T ≤ t → 0 < f t) : Tendsto (deriv f) atTop (𝓝 0) := by
  refine vanish_deriv_convex (h.1.differentiable (by decide)) (h.convex_sq hp).2
    (T := T) ?_
  refine monotoneOn_of_deriv_nonneg (convex_Ici _)
    (h.1.continuous_deriv (by decide)).continuousOn
    (fun t _ => (h.dd t).differentiableAt.differentiableWithinAt) fun t ht => ?_
  rw [(h.dd _).deriv]
  exact mul_nonneg (sub_nonneg.mpr (hp _ (interior_subset ht))) (hpos _ (interior_subset ht)).le

lemma limits : Tendsto f atTop (𝓝 0) ∧ Tendsto (deriv f) atTop (𝓝 0) := by
  obtain ⟨d,hd⟩ := hV.lower
  let T := a+d
  have hp : ∀ t, T ≤ t → a ≤ 2*V t := fun t ht => by unfold T at ht; linarith [hd t,le_abs_self t]
  refine ⟨(h.convex_sq hp).2,?_⟩
  rcases (h.no_zero_tail hV hp (x := T) le_rfl).lt_or_gt with hn|hn
  · have hpos : ∀ t, T ≤ t → 0 < (-f) t := by
      intro t ht
      rw [Pi.neg_apply,neg_pos]
      by_contra! h1
      obtain ⟨s,hs,hs'⟩ := intermediate_value_Icc ht h.1.continuous.continuousOn
        (show (0:ℝ) ∈ Icc (f T) (f t) from ⟨hn.le,h1⟩)
      exact h.no_zero_tail hV hp hs.1 hs'
    have hl := h.neg.positive_deriv_limit hp hpos
    rw [show deriv (-f) = -deriv f from funext fun t => (h.du t).neg.deriv] at hl
    simpa using hl.neg
  · apply h.positive_deriv_limit hp
    intro t ht
    by_contra! h1
    obtain ⟨s,hs,hs'⟩ := intermediate_value_Icc' ht h.1.continuous.continuousOn
      (show (0:ℝ) ∈ Icc (f t) (f T) from ⟨h1,hn.le⟩)
    exact h.no_zero_tail hV hp hs.1 hs'

lemma limits_left : Tendsto f atBot (𝓝 0) ∧ Tendsto (deriv f) atBot (𝓝 0) := by
  obtain ⟨h1,h2⟩ := (h.reflect hV).limits hV
  rw [h.reflect_deriv] at h2
  exact ⟨by simpa [Function.comp_def] using h1.comp tendsto_neg_atBot_atTop,
    by simpa [Function.comp_def] using (h2.comp tendsto_neg_atBot_atTop).neg⟩

end LineMode
end Tangential

