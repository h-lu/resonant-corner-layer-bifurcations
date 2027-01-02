module
public import Proofs.LowerShot

/-! Identification of one-variable solutions with the tangentially constant
whole-plane cells. -/
@[expose] public noncomputable section
namespace Tangential
open Set Filter
open scoped Topology ContDiff

structure LineDeficit (V w : Line) : Prop where
  diff : Differentiable ℝ w
  dd : ∀ t, HasDerivAt (deriv w) ((2*V t-w t)*w t) t
  bd : ∃ B : ℝ, ∀ t, w t ≤ B
  pos : ∀ t, 0 < w t

lemma line_iff_lift {V : Line} : MatchedLine V ↔ Matched (liftLine V) := by
  refine ⟨MatchedLine.lift,?_⟩
  rintro ⟨hr,he,B,hB⟩
  refine ⟨hr.comp (contDiff_id.prodMk (contDiff_const (c := (0:ℝ)))),fun t => ?_,
    B,fun t => hB (t,0) trivial⟩
  rw [lap_line] at he
  exact he (t,0)

namespace LineDeficit
variable {V w : Line} (h : LineDeficit V w)
include h

lemma du (t : ℝ) : HasDerivAt w (deriv w t) t := (h.diff t).hasDerivAt
lemma deriv_cont : Continuous (deriv w) :=
  continuous_iff_continuousAt.mpr fun t => (h.dd t).continuousAt
lemma reg (hc : Continuous V) : ContDiff ℝ 2 w := by
  have h1 : ContDiff ℝ (0+1) (deriv w) := by
    refine contDiff_succ_iff_deriv.mpr ⟨fun t => (h.dd t).differentiableAt,by simp,?_⟩
    rw [contDiff_zero]
    rw [show deriv (deriv w) = fun t => (2 * V t - w t)*w t from funext fun t => (h.dd t).deriv]
    exact ((continuous_const.mul hc).sub h.diff.continuous).mul h.diff.continuous
  exact (show ContDiff ℝ (1+1) w from contDiff_succ_iff_deriv.mpr ⟨h.diff,by simp,h1⟩)

lemma lift (hc : Continuous V) : PositiveCell V (liftLine w) := by
  obtain ⟨B,hB⟩ := h.bd
  refine ⟨⟨contDiff_line (h.reg hc),fun x => ?_⟩,⟨B,fun x _ => ?_⟩,fun x => h.pos x.1⟩
  · rw [lap_line]
    unfold liftLine
    rw [(h.dd _).deriv]
    ring
  · exact (abs_of_pos (h.pos x.1)).le.trans (hB x.1)

lemma matched (hV : IsUpper V) : MatchedLine (V-w) :=
  line_iff_lift.mpr ((hV.matched.reduction (fun s => (hV.pos s).le) (liftLine w)).2
    (Or.inr (h.lift hV.continuous)))

lemma smooth (hV : IsUpper V) : ContDiff ℝ ∞ w := by
  have h1 : ContDiff ℝ ∞ (V - (V - w)) := hV.smooth.sub (h.matched hV).smooth
  rwa [sub_sub_cancel] at h1

lemma reflect (hV : IsUpper V) : LineDeficit V (fun t => w (-t)) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ => w (-s)) (-deriv w (-t)) t := by
    intro t
    simpa [Function.comp_def] using (h.du (-t)).comp t (hasDerivAt_id' t).neg
  obtain ⟨B,hB⟩ := h.bd
  refine ⟨fun t => (hd t).differentiableAt,?_,⟨B,fun t => hB (-t)⟩,fun t => h.pos _⟩
  intro t
  rw [show deriv (fun s : ℝ => w (-s)) = fun s => -deriv w (-s) from
    funext fun s => (hd s).deriv]
  simpa [Function.comp_def,hV.even] using! ((h.dd (-t)).comp t (hasDerivAt_id' t).neg).neg

end LineDeficit

lemma lineDeficit_of_lift {V w : Line} (h : PositiveCell V (liftLine w)) :
    LineDeficit V w := by
  have hr : ContDiff ℝ 2 w := h.1.1.comp (contDiff_id.prodMk (contDiff_const (c := (0:ℝ))))
  have hd := ((show ContDiff ℝ (1+1) w from hr).deriv').differentiable (by decide)
  obtain ⟨B,hB⟩ := h.2.1
  refine ⟨hr.differentiable (by decide),fun t => ?_,⟨B,fun t =>
    (le_abs_self _).trans (hB (t,0) trivial)⟩, fun t => h.2.2 (t,0)⟩
  have he := h.1.2 (t,0)
  rw [lap_line] at he
  change -deriv (deriv w) t + 2 * V t * w t = w t ^ 2 at he
  rw [← show deriv (deriv w) t = (2*V t-w t)*w t by nlinarith]
  exact (hd t).hasDerivAt

theorem lower_exists {V : Line} (hV : IsUpper V) (hb : ∀ t, V t ≤ |t|+2) :
    ∃ w : Line, LineDeficit V w ∧ (∀ t, w (-t) = w t) ∧
      deriv w 0 = 0 ∧ (∀ t, 0 < t → deriv w t < 0) := by
  obtain ⟨u,v,h0,hb',hv,h1,h2⟩ := Lower.half_line hV hb
  obtain ⟨hd,he,hh⟩ := even_extension (g := fun s => (2*V s-u s)*u s) h0 h1 h2
  refine ⟨(fun s : ℝ => u |s|),⟨hd,fun t => ?_,⟨10000,fun t => (hb' _ (abs_nonneg t)).2⟩,
    fun t => (hb' _ (abs_nonneg t)).1⟩,fun t => by simp,(he _ le_rfl).trans h0,
    fun t ht => (he t ht.le).trans_lt (hv _ ht)⟩
  simpa only [hV.abs_eq] using hh t

end Tangential

