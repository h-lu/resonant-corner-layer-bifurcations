module
public import Proofs.Spectrum.Sequence

/-! Sign of the first level on the upper and lower branches and a zero
of the second mode. -/
public noncomputable section
namespace Tangential
open MeasureTheory Filter Set
open scoped Topology

lemma rise_impossible {f g : Line} (hd : ∀ t, HasDerivAt f (g t) t)
    (h0 : f 0 = 0) (h : ∀ t, 0 < t → 0 < g t) (hl : Tendsto f atTop (𝓝 0)) : False := by
  have hm : StrictAntiOn (-f) (Ici (0:ℝ)) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici _)
      (fun t _ => (hd t).neg.continuousAt.continuousWithinAt) fun t ht => ?_
    rw [interior_Ici] at ht
    rw [(hd t).neg.deriv]
    exact neg_neg_of_pos (h _ ht)
  have hh := strictAnti_tendsto_pos hm (by simpa using! hl.neg) 0 le_rfl
  simp [h0] at hh

namespace LineMode
variable {V f g : Line} {a b : ℝ} (hf : LineMode V a f)
include hf

lemma center (hV : Confines V) (h : f 0 ≠ 0) : deriv f 0 = 0 := by
  obtain ⟨c,hc⟩ := (hf.reflect hV).simple hV hf
  have hc0 : c = 1 := by
    apply mul_right_cancel₀ h
    simpa using (congrFun hc 0).symm
  rw [hc0,one_smul] at hc
  have hh := congrFun hf.reflect_deriv 0
  rw [hc,neg_zero] at hh
  linarith

lemma different_has_zero (hg : LineMode V b g) (hV : Confines V)
    (ha : a ≠ b) (h : ∀ t, 0 < f t) : ∃ x, g x = 0 := by
  by_contra! hn
  have aux : ∀ y : Line, LineMode V b y → (∀ t, y t ≠ 0) → 0 < y 0 → False := by
    intro y hy hh hy0
    have hp := sign_constant hy.1.continuous ordConnected_univ
      (fun t _ => hh t) (mem_univ _) hy0
    have hx := integral_pos_of_integrable_nonneg_ne_zero
      (hf.1.continuous.mul hy.1.continuous) (hf.2.1.integrable_mul hy.2.1)
      (fun t => (mul_pos (h t) (hp t trivial)).le) (x := 0) (mul_pos (h 0) hy0).ne'
    exact hx.ne' (hf.orthogonal hy hV ha)
  rcases (hn 0).lt_or_gt with h0|h0
  · exact aux _ hg.neg (fun t => neg_ne_zero.mpr (hn _)) (neg_pos.mpr h0)
  exact aux _ hg hn h0

lemma upper_pos (hV : IsUpper V) (h : ∀ t, 0 < f t) : 0 < a := by
  by_contra! ha
  exact rise_impossible hf.dd (hf.center hV.confines (h 0).ne')
    (fun t _ => mul_pos (by linarith [hV.pos t]) (h t)) (hf.limits hV.confines).2

end LineMode

namespace LineDeficit
variable {V w f : Line} {a : ℝ} (hw : LineDeficit V w) (hV : IsUpper V)
include hw hV

lemma lower_first (hf : LineMode (V-w) a f) (hp : ∀ t, 0 < f t) : a < 0 := by
  by_contra! ha
  have hd : ∀ t, HasDerivAt (wr w f) ((w t+a)*w t*f t) t := by
    intro t
    convert wr_deriv (hw.diff t) (hf.du t).differentiableAt (hw.dd t) (hf.dd t) using 1
    rw [Pi.sub_apply]; ring
  refine rise_impossible hd ?_ (fun t _ => mul_pos
    (mul_pos (add_pos_of_pos_of_nonneg (hw.pos t) ha) (hw.pos t)) (hp t))
    (wr_lim ⟨hw.vanish hV,hw.vanish_deriv hV⟩ (hf.limits (hw.confines hV)))
  simp [wr, hw.center hV,hf.center (hw.confines hV) (hp 0).ne']

end LineDeficit

theorem IsUpper.spectrum {V : Line} (hV : IsUpper V) :
    ∃ (μ : ℝ) (φ : Line), 0 < μ ∧ LineSpectrum V (μ^2) φ := by
  obtain ⟨l,e,hm⟩ := hV.confines.mode_list
  have hp := (hm.mode 1 le_rfl).1.upper_pos hV hm.pos
  have h2 : 0 < l 2 := hp.trans (hm.inc (by simp) (by simp) (by decide : 1 < (2:ℕ)))
  exact ⟨Real.sqrt (l 1),e 1,Real.sqrt_pos.mpr hp,by rw [Real.sq_sqrt hp.le]; exact hm.spectrum hV.confines h2⟩

end Tangential

