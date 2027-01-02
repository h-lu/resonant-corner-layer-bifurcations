module
public import Resonant.Cubic.Hyperbolic

/-! Comparison by energy at equal heights. The derivative of the
energy difference changes sign only at `s=b`. -/
@[expose] public noncomputable section
namespace Corner.Cubic
open Filter Set Topology
set_option autoImplicit false

def surplus (V : Line) (b s : ℝ) :=
  deriv V s ^ 2 - 2/3 * (V s + 2*b) * (V s - b)^2

variable {V : Line} {b c : ℝ} (hV : Matched V)
include hV

lemma surplus_d (b t : ℝ) :
    HasDerivAt (surplus V b) (2 * (b^2 - t^2) * deriv V t) t := by
  have hd := (hV.1.differentiable (by decide) t).hasDerivAt
  convert ((hV.dd t).pow 2).sub (((hd.add_const (2*b)).const_mul (2/3)).mul
    ((hd.sub_const b).pow 2)) using 1
  · rfl
  · simp only [Pi.pow_apply]
    ring

lemma surplus_pos (hb : 0 < b) (he : V 0 = -2*b) (s : ℝ) (hs : 0 < s)
    (hlt : V s < b) : 0 < surplus V b s := by
  have hc : Continuous (surplus V b) :=
    continuous_iff_continuousAt.mpr fun t => (surplus_d hV b t).continuousAt
  rcases le_total s b with h|h
  · have hm : StrictMonoOn (surplus V b) (Icc 0 b) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hc.continuousOn fun t ht => ?_
      rw [interior_Icc] at ht
      rw [(surplus_d hV b t).deriv]
      exact mul_pos (mul_pos two_pos (sub_pos.mpr
        (pow_lt_pow_left₀ ht.2 ht.1.le (by decide : (2:ℕ) ≠ 0)))) (hV.rise _ ht.1)
    have h₀ : surplus V b 0 = 0 := by simp [surplus,hV.center,he]
    exact h₀.symm.trans_lt (hm ⟨le_rfl,hb.le⟩ ⟨hs.le,h⟩ hs)
  · have ha : StrictAntiOn (surplus V b) (Ici b) := by
      refine strictAntiOn_of_deriv_neg (convex_Ici _) hc.continuousOn fun t ht => ?_
      rw [interior_Ici] at ht
      rw [(surplus_d hV b t).deriv]
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg two_pos (sub_neg.mpr
        (pow_lt_pow_left₀ ht hb.le (by decide : (2:ℕ) ≠ 0)))) (hV.rise _ (hb.trans ht))
    obtain ⟨x,hx,hx'⟩ := intermediate_value_Ici hV.1.continuous.continuousOn hV.tendsto
      (show b ∈ Ici (V s) from hlt.le)
    have hh : 0 < surplus V b x := by
      have hz := hV.rise _ (hs.trans_le hx)
      simpa [surplus,hx'] using sq_pos_of_pos hz
    exact hh.trans_le (ha.antitoneOn h (h.trans hx) hx)

lemma contact (hc : 0 < c) (he : V 0 = -4*c^2) (t : ℝ) (ht : 0 < t)
    (hh : W c t = V t) : deriv (W c) t < deriv V t := by
  have hp := surplus_pos hV (show 0 < 2*c^2 by positivity)
    (by rw [he]; ring) t ht (hh ▸ W_lt hc t)
  have hw := W_energy c t
  rw [hh] at hw
  unfold surplus at hp
  have hsq : deriv (W c) t ^ 2 < deriv V t ^ 2 := by linarith
  exact lt_of_not_ge fun h => (not_le.mpr hsq) (pow_le_pow_left₀ (hV.rise _ ht).le h _)

lemma comparison (hc : 0 < c) (he : V 0 = -4*c^2) (s : ℝ) (hs : 0 < s) :
    W c s < V s := by
  let g := W c - V
  have hd (t : ℝ) : HasDerivAt g (deriv (W c) t - deriv V t) t :=
    (dW c t).differentiableAt.hasDerivAt.sub
      (hV.1.differentiable (by decide) t).hasDerivAt
  have hg : Continuous g := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have h₀ : g 0 = 0 := by simp [g,he]
  have hh : IsLocalMax g 0 := by
    refine isLocalMax_of_deriv_deriv_neg ?_ ?_ hg.continuousAt
    · rw [show deriv g = (deriv (W c)) - deriv V from funext fun t => (hd t).deriv,
        ((ddW_zero c).sub (hV.dd 0)).deriv,he]
      nlinarith [show 0 < c^4 by positivity]
    · rw [(hd 0).deriv,(dW c 0).deriv,hV.center]
      simp
  have hn (t : ℝ) (ht : 0 < t) : g t ≤ 0 := by
    obtain ⟨x,hx,hx',hxt⟩ := ((eventually_mem_nhdsWithin (s := Ioi (0:ℝ)) (a := 0)).and
      ((eventually_nhdsWithin_of_eventually_nhds (s := Ioi (0:ℝ))
        (show ∀ᶠ y in 𝓝 0, g y ≤ g 0 from hh)).and
        (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds ht)))).exists
    refine Tangential.barrier_nonpos hxt.le hg (hx'.trans h₀.le) fun y hy hy' => ?_
    exact ⟨_,hd y,sub_neg.mpr (contact hV hc he _ (lt_of_lt_of_le hx hy.1)
      (sub_eq_zero.mp hy'))⟩
  refine lt_of_le_of_ne (sub_nonpos.mp (hn s hs)) fun h => ?_
  have hmax : IsLocalMax g s := by
    filter_upwards [eventually_gt_nhds hs] with t ht
    exact (hn t ht).trans (show 0 ≤ g s by simp [g,h])
  exact (sub_neg.mpr (contact hV hc he s hs h)).ne (hmax.hasDerivAt_eq_zero (hd s))

end Corner.Cubic
