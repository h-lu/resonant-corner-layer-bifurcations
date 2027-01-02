module
public import Resonant.Cubic.Potential

/-! The first two even levels needed for the sign. We use a Wronskian
on the first and last nodal intervals, with strict inequalities inherited
from the potential comparison. -/
public noncomputable section
namespace Corner.Cubic
open MeasureTheory Filter Set Topology
open Tangential (wr wr_deriv wr_lim sign_constant)
set_option autoImplicit false

variable {V f : Line} {c a r : ℝ} {v : Normal}

lemma ground_bound (hv : Calibrated v) (hc : 0 < c) (he : v.lower 0 = -4*c^2) :
    v.a < 5*c^2 := by
  by_contra! ha
  have hm := hv.mode.transfer
  have hd (t) : HasDerivAt (wr v.φ (first c))
      ((2*(v.lower t-W c t)+(v.a-5*c^2))*v.φ t*first c t) t := by
    convert wr_deriv (hm.du t).differentiableAt (dfirst c t).differentiableAt
      (hm.dd t) (ddfirst c t) using 1
    ring
  refine Tangential.rise_impossible hd ?_ ?_
    (wr_lim (hm.limits hv.lower.confines) (first_lim hc))
  · simp [wr,hm.center hv.lower.confines (hv.pos 0).ne',(dfirst c 0).deriv]
  · intro t ht
    exact mul_pos (mul_pos (by linarith [comparison hv.lower hc he t ht])
      (hv.pos _)) (pow_pos (Q_pos _ _) _)

lemma first_zero {s : ℝ} (h : Continuous f) (h₀ : 0 < f 0) (hs : 0 ≤ s) (he : f s = 0) :
    ∃ x, 0 < x ∧ x ≤ s ∧ f x = 0 ∧ ∀ t ∈ Ico 0 x, 0 < f t := by
  let S := Ici (0:ℝ) ∩ {t | f t = 0}
  have hb : BddBelow S := ⟨0,fun _ ht => ht.1⟩
  have hc : IsClosed S := isClosed_Ici.inter (isClosed_eq h continuous_const)
  have hh := hc.csInf_mem ⟨s,hs,he⟩ hb
  have hx : 0 < sInf S := lt_of_le_of_ne hh.1 fun e => h₀.ne' (e.symm ▸ hh.2)
  refine ⟨_,hx,csInf_le hb ⟨hs,he⟩,hh.2,sign_constant h ordConnected_Ico ?_ ⟨le_rfl,hx⟩ h₀⟩
  exact fun t ht he' => ht.2.not_ge (csInf_le hb ⟨ht.1,he'⟩)

lemma left_slope {x : ℝ} (h : DifferentiableAt ℝ f x) (hx : 0 < x)
    (hz : f x = 0) (hp : ∀ t ∈ Ico 0 x, 0 < f t) : deriv f x ≤ 0 := by
  refine le_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp h.hasDerivAt).1 ?_
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (eventually_gt_nhds hx)] with t ht ht'
  rw [slope_def_field,hz,sub_zero]
  exact div_nonpos_of_nonneg_of_nonpos (hp _ ⟨ht'.le,ht⟩).le (sub_nonpos.mpr (le_of_lt ht))

lemma next_wr (hf : Tangential.LineMode V a f) (c t : ℝ) :
    HasDerivAt (wr f (nextEven c))
      ((2*(V t-W c t)+(3*c^2-a))*f t*nextEven c t) t := by
  convert wr_deriv (hf.du t).differentiableAt (dnext c t).differentiableAt
    (hf.dd t) (ddnext c t) using 1
  ring

variable (hV : Matched V) (hc : 0 < c) (he : V 0 = -4*c^2) (ha : a ≤ 3*c^2)
include hV hc he ha

lemma no_early_zero (hf : Tangential.LineMode V a f) (h₀ : 0 < f 0)
    (hr : nextEven c r = 0) (hn : ∀ t, 0 ≤ t → t < r → nextEven c t < 0)
    {s : ℝ} (hs : 0 ≤ s) (hz : f s = 0) : r < s := by
  by_contra! hs'
  obtain ⟨x,hx,hxs,hfx,hpos⟩ := first_zero hf.1.continuous h₀ hs hz
  have hxr := hxs.trans hs'
  have hm : StrictAntiOn (wr f (nextEven c)) (Icc 0 x) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun t _ => (next_wr hf c t).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(next_wr hf c t).deriv]
    exact mul_neg_of_pos_of_neg (mul_pos (by linarith [comparison hV hc he _ ht.1])
      (hpos t ⟨ht.1.le,ht.2⟩)) (hn _ ht.1.le (ht.2.trans_le hxr))
  have h := hm ⟨le_rfl,hx.le⟩ ⟨hx.le,le_rfl⟩ hx
  have h₁ := left_slope (hf.du x).differentiableAt hx hfx hpos
  have h₂ : nextEven c x ≤ 0 := hxr.eq_or_lt.elim (fun e => e ▸ hr.le) (fun h => (hn _ hx.le h).le)
  simp only [wr,hfx,hf.center hV.confines h₀.ne',(dnext c 0).deriv,T_zero] at h
  linarith [mul_nonneg_of_nonpos_of_nonpos h₁ h₂]

lemma no_late_zero (hf : Tangential.LineMode V a f) (hr : 0 < r)
    (hnext : ∀ t, r < t → 0 < nextEven c t)
    {s : ℝ} (hs : r < s) (hz : f s = 0) (hp : ∀ t, s < t → 0 < f t) : False := by
  have hm : StrictAntiOn (-wr f (nextEven c)) (Ici s) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici _)
      (fun t _ => (next_wr hf c t).neg.continuousAt.continuousWithinAt) fun t ht => ?_
    rw [interior_Ici] at ht
    rw [(next_wr hf c t).neg.deriv]
    exact neg_neg_of_pos (mul_pos (mul_pos
      (by linarith [comparison hV hc he t (hr.trans (hs.trans ht))]) (hp _ ht))
        (hnext _ (hs.trans ht)))
  have hl := wr_lim (hf.limits hV.confines) (next_lim hc)
  have h := Tangential.strictAnti_tendsto_pos hm (by simpa using! hl.neg) s le_rfl
  have hd : 0 ≤ deriv f s := by
    by_contra! h'
    obtain ⟨x,hx,hxs⟩ := ((Tangential.deriv_neg_right (hf.du s) h').and
      (eventually_mem_nhdsWithin (a := s) (s := Ioi s))).exists
    exact (hp x hxs).not_ge (hx.le.trans hz.le)
  simp only [Pi.neg_apply,neg_pos,wr,hz,zero_mul,sub_zero] at h
  exact h.not_ge (mul_nonneg hd (hnext s hs).le)

lemma no_node (hf : Tangential.LineMode V a f) (h₀ : f 0 ≠ 0) {x : ℝ} (hz : f x = 0) :
    False := by
  obtain ⟨r,hr,hr',hn,hp⟩ := next_node hc
  obtain ⟨s,hs,hz,hnz⟩ := hf.last_zero hV.confines hz
  have hrs : r < s := by
    rcases h₀.lt_or_gt with h|h
    · exact no_early_zero hV hc he ha hf.neg (neg_pos.mpr h) hr' hn hs (by simp [hz])
    · exact no_early_zero hV hc he ha hf h hr' hn hs hz
  have ht : s < s+1 := by linarith
  rcases (hnz _ ht).lt_or_gt with h|h
  · exact no_late_zero hV hc he ha hf.neg hr hp hrs (by simp [hz])
      (sign_constant hf.1.continuous.neg ordConnected_Ioi
        (fun t ht => neg_ne_zero.mpr (hnz t ht)) (mem_Ioi.mpr ht) (neg_pos.mpr h))
  · exact no_late_zero hV hc he ha hf hr hp hrs hz
      (sign_constant hf.1.continuous ordConnected_Ioi hnz (mem_Ioi.mpr ht) h)

omit hV hc he ha in
lemma even_gap (hv : Calibrated v) (hf : Tangential.LineMode v.lower a f)
    (h₀ : f 0 ≠ 0) (hne : a ≠ -v.a) : 3*v.a/5 < a := by
  let c := Real.sqrt (-v.lower 0/4)
  have hpos : 0 < -v.lower 0/4 := by linarith [hv.lower_zero]
  have hc : 0 < c := Real.sqrt_pos.mpr hpos
  have he : v.lower 0 = -4*c^2 := by
    unfold c
    rw [Real.sq_sqrt hpos.le]
    ring
  obtain ⟨x,hx⟩ := hv.mode.transfer.different_has_zero hf hv.lower.confines hne.symm hv.pos
  by_contra! h
  exact no_node hv.lower hc he (by linarith [ground_bound hv hc he]) hf h₀ hx

end Corner.Cubic
