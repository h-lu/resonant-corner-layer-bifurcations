module
public import Proofs.LineDeficit

/-! Uniform normal confinement for whole-plane deficits, without assuming
periodicity or compactness in the tangential coordinate. -/
@[expose] public noncomputable section
namespace Tangential
open Set Filter
open scoped Topology ContDiff

def expLine (B a q : ℝ) : Line := fun t => B * Real.exp (a+q*t)

lemma expLine_d (B a q t : ℝ) :
    HasDerivAt (expLine B a q) (expLine B a q t*q) t := by
  have h := (((((hasDerivAt_id' t).const_mul q).const_add a).exp).const_mul B)
  rw [mul_one,← mul_assoc] at h
  exact h

lemma expLine_lap (B a q : ℝ) (x : Pt) :
    lap (liftLine (expLine B a q)) x = q^2 * expLine B a q x.1 := by
  rw [lap_line,show deriv (expLine B a q) = fun t => expLine B a q t*q from
    funext fun t => (expLine_d _ _ _ _).deriv]
  unfold liftLine
  rw [((expLine_d _ _ _ _).mul_const q).deriv]
  ring

theorem exponential_comparison {W : Field} (hc : ContDiff ℝ 2 W)
    {B T b : ℝ} (hB : 0 < B) (hb : 0 < b) (hm : ∀ x, W x ≤ B)
    (he : ∀ x, T < |x.1| → b^2 * W x ≤ lap W x) :
    ∀ x, W x ≤ (B * Real.exp (b*T)) * Real.exp (-b * |x.1|) := by
  have aux (q : ℝ) (hq : |q| = b) : ∀ x, W x ≤ expLine B (b*T) q x.1 := by
    let f := liftLine (expLine B (b*T) q)
    have hf : ContDiff ℝ 2 f := contDiff_line (by unfold expLine; fun_prop)
    have hg : ContDiff ℝ 2 (W-f) := hc.sub hf
    intro x
    apply sub_nonpos.mp
    refine compare_nonpos isClosed_univ hg.continuous.continuousOn (fun _ _ => hg.contDiffAt)
      ⟨B, fun y _ => (sub_le_self (W y) (show 0 ≤ f y from
        mul_nonneg hB.le (Real.exp_pos _).le)).trans (hm _)⟩ (by simp) ?_ x (mem_univ x)
    intro a ha
    refine ⟨b^2*a,by positivity,fun y _ hy => ?_⟩
    have ht : T < |y.1| := by
      by_contra! ht
      have hg' : |q*y.1| ≤ b*T := by
        rw [abs_mul,hq]
        exact mul_le_mul_of_nonneg_left ht hb.le
      have hh : 0 ≤ b*T+q*y.1 := by linarith [(abs_le.mp hg').1]
      have hh' : B ≤ f y := le_mul_of_one_le_right hB.le (Real.one_le_exp_iff.mpr hh)
      rw [Pi.sub_apply] at hy
      linarith [hm y]
    rw [lap_sub hc.contDiffAt hf.contDiffAt]
    have hq' : q ^ 2 = b ^ 2 := by rw [← hq,sq_abs]
    have hh : lap f y = b^2*f y := by unfold f; rw [expLine_lap,hq']; rfl
    rw [hh]
    calc
      _ ≤ b ^ 2 * (W y - f y) := mul_le_mul_of_nonneg_left hy (sq_nonneg _)
      _ ≤ _ := by rw [mul_sub]; exact sub_le_sub (he y ht) le_rfl
  intro x
  rw [mul_assoc,← Real.exp_add]
  rcases le_total 0 x.1 with hp|hn
  · rw [abs_of_nonneg hp]
    exact aux (-b) (by simp [abs_of_pos hb]) x
  · rw [abs_of_nonpos hn,neg_mul_neg]
    exact aux b (abs_of_pos hb) x

theorem IsUpper.uniform_decay {V : Line} (hV : IsUpper V) {B b : ℝ} (hB : 0 < B)
    (hb : 0 < b) : ∃ C : ℝ, 0 < C ∧
      ∀ W, PositiveCell V W → Uniform univ W B →
      ∀ x, |W x| ≤ C * Real.exp (-b * |x.1|) := by
  let T := (B+b^2)/2
  refine ⟨B*Real.exp (b*T),by positivity,fun W hW hM => ?_⟩
  have hm : ∀ x, W x ≤ B := fun x => (le_abs_self _).trans (hM x trivial)
  intro x
  rw [abs_of_pos (hW.2.2 _)]
  refine exponential_comparison hW.1.1 hB hb hm (fun y hy => ?_) x
  have h1 : b^2 ≤ 2 * V y.1 - W y := by unfold T at hy; linarith [hm y,hV.above y.1]
  have h2 := mul_le_mul_of_nonneg_right h1 (hW.2.2 y).le
  nlinarith [hW.1.2 y]

namespace LineDeficit
variable {V w : Line} (h : LineDeficit V w) (hV : IsUpper V)
include h hV

lemma exp_decay (b : ℝ) (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ t, w t ≤ C * Real.exp (-b * |t|) := by
  have hl := h.lift hV.continuous
  obtain ⟨B,hB⟩ := hl.2.1
  have hB' : 0 < B := (abs_pos.mpr (hl.2.2 0).ne').trans_le (hB _ trivial)
  obtain ⟨C,hC,hm⟩ := hV.uniform_decay hB' hb
  exact ⟨C,hC,fun t => (le_abs_self _).trans (hm _ hl hB (t,0))⟩

lemma vanish_pow (n : ℕ) : Tendsto (fun t => t^n * w t) atTop (𝓝 0) := by
  obtain ⟨C,_,hC⟩ := h.exp_decay hV 1 one_pos
  have ht : Tendsto (fun t : ℝ => C * (t^n * Real.exp (-t))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with t ht
    exact mul_nonneg (pow_nonneg ht _) (h.pos t).le
  · filter_upwards [eventually_ge_atTop 0] with t ht
    specialize hC t
    rw [abs_of_nonneg ht,neg_one_mul] at hC
    exact (mul_le_mul_of_nonneg_left hC (pow_nonneg ht n)).trans_eq (by ring)

lemma vanish : Tendsto w atTop (𝓝 0) := by simpa using h.vanish_pow hV 0

end LineDeficit

lemma vanish_deriv_convex {w : Line} (hd : Differentiable ℝ w)
    (hw : Tendsto w atTop (𝓝 0)) {T : ℝ} (hm : MonotoneOn (deriv w) (Ici T)) :
    Tendsto (deriv w) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t => w t - w (t-1)) atTop (𝓝 0) := by
    simpa [sub_eq_add_neg] using hw.sub (hw.comp (tendsto_atTop_add_const_right atTop (-1) tendsto_id))
  have h2 : Tendsto (fun t => w (t+1) - w t) atTop (𝓝 0) := by
    simpa using (hw.comp (tendsto_atTop_add_const_right atTop 1 tendsto_id)).sub hw
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_
  · filter_upwards [eventually_ge_atTop (T+1)] with t ht
    obtain ⟨s,hs,h⟩ := mv_step (v := deriv w) (fun x _ => (hd x).hasDerivAt)
      (show t-1 < t by linarith)
    rw [show t-(t-1) = 1 by ring,one_mul] at h
    exact h.le.trans (hm (show T ≤ s by linarith [hs.1]) (show T ≤ t by linarith) hs.2.le)
  · filter_upwards [eventually_ge_atTop T] with t ht
    obtain ⟨s,hs,h⟩ := mv_step (v := deriv w) (fun x _ => (hd x).hasDerivAt)
      (show t < t+1 by linarith)
    rw [add_sub_cancel_left,one_mul] at h
    exact (hm ht (ht.trans hs.1.le) hs.1.le).trans h.ge

namespace LineDeficit
variable {V w : Line} (h : LineDeficit V w) (hV : IsUpper V)
include h hV

lemma vanish_deriv : Tendsto (deriv w) atTop (𝓝 0) := by
  obtain ⟨B,hB⟩ := h.bd
  apply vanish_deriv_convex h.diff (h.vanish hV) (T := B)
  refine monotoneOn_of_deriv_nonneg (convex_Ici _) h.deriv_cont.continuousOn
    (fun t _ => (h.dd t).differentiableAt.differentiableWithinAt) (fun t ht => ?_)
  rw [(h.dd _).deriv]
  have h1 : B ≤ t := interior_subset ht
  exact mul_nonneg (by linarith [hB t,hV.above t,le_abs_self t,abs_nonneg t]) (h.pos t).le

lemma vanish_mul : Tendsto (fun t => V t * w t) atTop (𝓝 0) := by
  obtain ⟨B,hB⟩ := hV.matched.2.2
  have h1 : Tendsto (fun t => (t+B) * w t) atTop (𝓝 0) := by
    simp_rw [add_mul]
    simpa using (h.vanish_pow hV 1).add ((h.vanish hV).const_mul B)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall (fun t => mul_nonneg (hV.pos t).le (h.pos t).le)) ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  have hh := (abs_le.mp (hB t)).2
  rw [abs_of_nonneg ht] at hh
  exact mul_le_mul_of_nonneg_right (by linarith) (h.pos t).le


end LineDeficit
end Tangential
