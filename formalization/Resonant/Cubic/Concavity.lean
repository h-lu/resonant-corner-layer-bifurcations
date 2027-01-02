module
public import Resonant.Inverse.ForcedDecay

/-! Derivative signs and strict log concavity on the positive half-line.
The positive energy is the integral of `2 V' φ²` on the remaining ray. -/
@[expose] public noncomputable section
namespace Corner
open MeasureTheory Filter Set Topology
open scoped ContDiff
set_option autoImplicit false

lemma Matched.rise {V : Line} (h : Matched V) (s : ℝ) (hs : 0 < s) : 0 < deriv V s := by
  obtain ⟨U,L,a,μ,φ,ψ,H⟩ := Tangential.exists_lines
  specialize H 0 0 0 0 0
  have hh : Tangential.MatchedLine V ↔ V = U ∨ V = L := H.2.2.1 V
  have hd : 0 < deriv U s ∧ 0 < deriv L s := H.2.2.2.2.2.2.2.1 s hs
  rcases hh.mp h.transfer with rfl|rfl
  · exact hd.1
  · exact hd.2

lemma Matched.strict {V : Line} (h : Matched V) : StrictMonoOn V (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _) h.1.continuous.continuousOn ?_
  intro t ht
  rw [interior_Ici] at ht
  exact h.rise t ht

lemma Matched.center {V : Line} (h : Matched V) : deriv V 0 = 0 := by
  have he : (fun t => V (-t)) = V := funext h.even
  have hh := congrArg (fun f : Line => deriv f 0) he
  simp only [deriv_comp_neg,neg_zero] at hh
  linarith

lemma Matched.dd {V : Line} (h : Matched V) (s : ℝ) :
    HasDerivAt (deriv V) (V s ^ 2 - s ^ 2) s := by
  have hh := h.2.1 s
  simp only [iteratedDeriv_succ,iteratedDeriv_zero] at hh
  rw [show V s ^ 2 - s ^ 2 = deriv (deriv V) s by linarith]
  exact ((contDiff_infty_iff_deriv.mp h.smooth).2.differentiable (by simp) s).hasDerivAt

namespace Cubic
variable {v : Normal} (hv : Calibrated v)

def excess (v : Normal) (t : ℝ) :=
  deriv v.φ t ^ 2 - (2*v.lower t - -v.a) * v.φ t ^ 2

def rate (v : Normal) (t : ℝ) := -deriv v.φ t / v.φ t

include hv

lemma excess_d (s : ℝ) :
    HasDerivAt (excess v) (-2 * deriv v.lower s * v.φ s ^ 2) s := by
  have hh := (hv.lower.1.differentiable (by decide) s).hasDerivAt
  have hm := hv.mode.transfer
  convert ((hm.dd s).pow 2).sub (((hh.const_mul 2).sub_const (-v.a)).mul ((hm.du s).pow 2))
    using 1
  · rfl
  · simp only [Pi.pow_apply]
    ring

lemma excess_pos (s : ℝ) (hs : 0 ≤ s) : 0 < excess v s := by
  refine Tangential.strictAnti_tendsto_pos (a := 0) ?_ ?_ s hs
  · refine strictAntiOn_of_deriv_neg (convex_Ici _)
      (fun t _ => (excess_d hv t).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [interior_Ici] at ht
    rw [(excess_d hv t).deriv]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (hv.lower.rise t ht))
      (pow_pos (hv.pos _) _)
  · have hg : PolynomialGrowth (fun t => 2*v.lower t - -v.a) := by
      simp only [sub_neg_eq_add]
      exact ((PolynomialGrowth.const 2).mul hv.lower.growth).add (PolynomialGrowth.const _)
    exact ((hv.tail.slope.pow (by decide : 0 < 2)).sub
      ((hv.tail.value.pow (by decide : 0 < 2)).swap hg)).1.lim

lemma rate_mono : StrictMonoOn (rate v) (Ici 0) := by
  have hd (s : ℝ) : HasDerivAt (rate v) (excess v s / v.φ s ^ 2) s := by
    have hm := hv.mode.transfer
    convert (hm.dd s).neg.div (hm.du s) (hv.pos s).ne' using 1
    · rfl
    · unfold excess
      simp only [Pi.neg_apply]
      ring
  refine strictMonoOn_of_deriv_pos (convex_Ici _)
    (fun t _ => (hd t).continuousAt.continuousWithinAt) fun t ht => ?_
  rw [(hd t).deriv]
  exact div_pos (excess_pos hv _ (interior_subset ht)) (pow_pos (hv.pos _) _)

lemma rate_pos (s : ℝ) (hs : 0 < s) : 0 < rate v s := by
  have h0 : rate v 0 = 0 := by
    rw [rate,hv.mode.transfer.center hv.lower.confines (hv.pos 0).ne',neg_zero,zero_div]
  exact h0.symm.trans_lt (rate_mono hv (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs.le) hs)

lemma decreasing : StrictAntiOn v.φ (Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici _) hv.smooth.continuous.continuousOn ?_
  intro t ht
  rw [interior_Ici] at ht
  have h := rate_pos hv t ht
  rw [rate,lt_div_iff₀ (hv.pos t),zero_mul,neg_pos] at h
  exact h

lemma half_height : ∃ x, 0 < x ∧ v.φ x = v.φ 0 / 2 := by
  have h₀ := hv.pos 0
  obtain ⟨t,ht,ht'⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (hv.tail.value.1.lim.eventually (gt_mem_nhds (show 0 < v.φ 0 / 2 by linarith)))).exists
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc' ht.le hv.smooth.continuous.continuousOn
    (show v.φ 0 / 2 ∈ Icc (v.φ t) (v.φ 0) from ⟨ht'.le,by linarith⟩)
  exact ⟨x,hx.1.lt_of_ne (by rintro rfl; linarith),he⟩

end Cubic
end Corner
