module
public import Proofs.Spectrum.First

/-! The negative derivative of the line deficit is a strict positive
supersolution on the open half-line. This rules out nonpositive levels
for modes having a zero, without assuming Sturm oscillation. -/
public noncomputable section
namespace Tangential
open Set Filter
open scoped Topology ContDiff

namespace LineDeficit
variable {V w f : Line} {a : ℝ} (hw : LineDeficit V w) (hV : IsUpper V)
include hw

lemma dd_fun : deriv (deriv w) = fun t => (2*V t-w t)*w t := funext fun t => (hw.dd t).deriv

include hV

lemma third (t : ℝ) : HasDerivAt (deriv (deriv w))
    (2 * (V-w) t * deriv w t + 2 * deriv V t * w t) t := by
  rw [hw.dd_fun]
  have hd := (hV.matched.1.differentiable (by decide) t).hasDerivAt
  convert ((hd.const_mul 2).sub (hw.du t)).mul (hw.du t) using 1
  · simp only [Pi.sub_apply]; ring

lemma vanish_second : Tendsto (deriv (deriv w)) atTop (𝓝 0) := by
  rw [hw.dd_fun]
  simp_rw [sub_mul,mul_assoc]
  simpa using ((hw.vanish_mul hV).const_mul 2).sub ((hw.vanish hV).mul (hw.vanish hV))

lemma after_zero (hf : LineMode (V-w) a f) {s : ℝ} (hs : 0 ≤ s)
    (he : f s = 0) (hp : ∀ t, s < t → 0 < f t) : 0 < a := by
  by_contra! ha
  have hd : ∀ t, HasDerivAt (wr f (deriv w))
      ((-a*deriv w t-2*deriv V t*w t)*f t) t := by
    intro t
    convert wr_deriv (hf.du t).differentiableAt (hw.dd t).differentiableAt
      (hf.dd t) (hw.third hV t) using 1
    ring
  have hm : StrictAntiOn (wr f (deriv w)) (Ici s) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
    rw [interior_Ici]
    intro t ht
    have ht' := hs.trans_lt (mem_Ioi.mp ht)
    rw [(hd t).deriv]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr
      ((mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.mpr ha)
        (hw.strict_decreasing hV (hw.center hV) _ ht').le).trans_lt
        (mul_pos (mul_pos (by norm_num) (hV.increasing t ht')) (hw.pos t)))) (hp t ht)
  have hl := wr_lim (hf.limits (hw.confines hV)) ⟨hw.vanish_deriv hV,hw.vanish_second hV⟩
  have hh := strictAnti_tendsto_pos hm hl s le_rfl
  have hn : 0 ≤ deriv f s := by
    by_contra! h
    obtain ⟨x,hx,hx'⟩ := ((deriv_neg_right (hf.du s) h).and
      (eventually_mem_nhdsWithin (a := s) (s := Ioi s))).exists
    exact (hp x hx').not_ge (hx.le.trans he.le)
  rw [wr,he,zero_mul,sub_zero] at hh
  exact hh.not_ge (mul_nonpos_of_nonneg_of_nonpos hn
    (hw.decreasing hV le_rfl (hw.center hV).le _ hs))

lemma nodal_pos (hf : LineMode (V-w) a f) {x : ℝ} (hx : f x = 0) : 0 < a := by
  obtain ⟨s,hs,he,hn⟩ := hf.last_zero (hw.confines hV) hx
  have ht : s < s + 1 := by linarith
  rcases (hn _ ht).lt_or_gt with h|h
  · exact hw.after_zero hV hf.neg hs (by simp [he]) (sign_constant hf.1.continuous.neg
      ordConnected_Ioi (fun t ht => neg_ne_zero.mpr (hn t ht))
      (mem_Ioi.mpr ht) (neg_pos.mpr h))
  · exact hw.after_zero hV hf hs he (sign_constant hf.1.continuous ordConnected_Ioi
      hn (mem_Ioi.mpr ht) h)

theorem spectrum : ∃ (a : ℝ) (φ : Line), 0 < a ∧ LineSpectrum (V-w) (-a) φ := by
  have hc := hw.confines hV
  obtain ⟨l,e,hm⟩ := hc.mode_list
  have h1 := (hm.mode 1 le_rfl).1
  have h2 := (hm.mode 2 (by decide)).1
  have hn := hw.lower_first hV h1 hm.pos
  have hlt : l 1 < l 2 := hm.inc (by simp) (by simp) (by decide : 1 < (2:ℕ))
  obtain ⟨x,hx⟩ := h1.different_has_zero h2 hc hlt.ne hm.pos
  exact ⟨-l 1,e 1,neg_pos.mpr hn,by rw [neg_neg]; exact hm.spectrum hc (hw.nodal_pos hV h2 hx)⟩

end LineDeficit
end Tangential

