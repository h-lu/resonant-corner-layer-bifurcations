module
public import Proofs.Crossing

/-! Complete classification of the matched lines before adding spectral data. -/
public noncomputable section
namespace Tangential
open Set
open scoped ContDiff

namespace LineDeficit
variable {V w : Line} (h : LineDeficit V w) (hV : IsUpper V)
include h hV

theorem classify (X : Line) : MatchedLine X ↔ X = V ∨ X = V-w := by
  constructor
  · intro hX
    have he : liftLine V - liftLine (V-X) = liftLine X := by
      ext x
      simp [liftLine]
    have hm : Matched (liftLine V - liftLine (V-X)) := he.symm ▸ hX.lift
    rcases (hV.matched.reduction (fun t => (hV.pos t).le) _).mp hm with hz|hp
    · left
      ext t
      exact (sub_eq_zero.mp (show V t - X t = 0 from congrFun hz (t,0))).symm
    · right
      rw [← (lineDeficit_of_lift hp).unique h hV,sub_sub_cancel]
  · rintro (rfl|rfl)
    · exact hV.matched
    exact h.matched hV

lemma lower_neg : (V-w) 0 < 0 := by
  rw [Pi.sub_apply]
  linarith [h.at_critical hV le_rfl (h.center hV),hV.pos 0]

lemma lower_deriv (s : ℝ) (hs : 0 < s) : 0 < deriv (V-w) s := by
  rw [deriv_sub (hV.matched.1.differentiable (by decide) _) (h.diff _)]
  exact sub_pos.mpr ((h.strict_decreasing hV (h.center hV) s hs).trans (hV.increasing s hs))

lemma positive_lift_iff (z : Line) : PositiveCell V (liftLine z) ↔ z = w :=
  ⟨fun hz => (lineDeficit_of_lift hz).unique h hV,fun he => he.symm ▸ h.lift hV.continuous⟩

end LineDeficit

theorem matched_profiles : ∃ V U : Line, MatchedLine V ∧ MatchedLine U ∧
    (∀ X, MatchedLine X ↔ X = V ∨ X = U) ∧ ContDiff ℝ ∞ V ∧ ContDiff ℝ ∞ U ∧
    (∀ s, |s| < V s ∧ U s < V s ∧ V (-s) = V s ∧ U (-s) = U s) ∧ U 0 < 0 ∧
    (∀ s : ℝ, 0 < s → 0 < deriv V s ∧ 0 < deriv U s) ∧
    (∀ w : Line, PositiveCell V (liftLine w) ↔ w = V-U) := by
  obtain ⟨V,hV,hb⟩ := upper_exists
  obtain ⟨w,h,hw,_⟩ := lower_exists hV hb
  refine ⟨V,V-w,hV.matched,h.matched hV,h.classify hV,hV.smooth,(h.matched hV).smooth,?_,
    h.lower_neg hV,fun s hs => ⟨hV.increasing s hs,h.lower_deriv hV s hs⟩,?_⟩
  · intro s
    exact ⟨hV.above s,sub_lt_self _ (h.pos _),hV.even s,
      by simp [Pi.sub_apply,hV.even,hw]⟩
  · rw [sub_sub_cancel]
    exact h.positive_lift_iff hV

theorem Cells.Lines.isUpper {c : Cells} (h : c.Lines) : IsUpper c.upper :=
  ⟨h.1,fun t => (h.2.2.2.2.2.1 t).1,fun t => (h.2.2.2.2.2.1 t).2.2.1,
    fun t ht => (h.2.2.2.2.2.2.2.1 t ht).1⟩

theorem Cells.Lines.deficit {c : Cells} (h : c.Lines) : LineDeficit c.upper c.w₀ :=
  lineDeficit_of_lift ((h.2.2.2.2.2.2.2.2.1 _).2 rfl)

theorem Cells.Lines.amplitude {c : Cells} (h : c.Lines) {W : Field} (hw : PositiveCell c.upper W) :
    c.v₀ ≤ supAbs univ W :=
  hw.amplitude (fun s => mul_le_mul_of_nonneg_left (h.isUpper.minimum s) (by norm_num))

end Tangential

