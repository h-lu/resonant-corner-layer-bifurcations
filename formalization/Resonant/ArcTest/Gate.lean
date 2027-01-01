module
public import Resonant.ArcTest.Extend

@[expose] public noncomputable section
namespace Corner.ArcTest
open Set Filter Topology Metric MeasureTheory TopologicalSpace 
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
open Meridian (positive)
open AngularCut AngularLimit
variable {d g φ : ℝ → ℂ} {F G : Line}
  {a b c x y z t r s l m p q ε δ C L R T : ℝ} {u : ℂ}

open Real (smoothTransition)

def panel (a b l r : ℝ) (x : ℝ) :=
  smoothTransition ((x-a)/(l-a)) * smoothTransition ((b-x)/(b-r))

lemma panel_smooth (a b l r : ℝ) : ContDiff ℝ ∞ (panel a b l r) := by
  apply ContDiff.mul <;> apply Real.smoothTransition.contDiff.comp <;> fun_prop

lemma panel_zero (hl : a < l) (hr : r < b) (hx : x ∉ Icc a b) : panel a b l r x = 0 := by
  unfold panel
  simp only [mem_Icc,not_and_or,not_le] at hx
  rcases hx with h|h
  · rw [Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le) (sub_nonneg.mpr hl.le)),zero_mul]
  rw [Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le) (sub_nonneg.mpr hr.le)),mul_zero]

lemma panel_one (hl : a < l) (hr : r < b) (hx : x ∈ Icc l r) : panel a b l r x = 1 := by
  unfold panel
  rw [Real.smoothTransition.one_of_one_le
    ((one_le_div (sub_pos.mpr hl)).mpr (by linarith [hx.1])),
    Real.smoothTransition.one_of_one_le
    ((one_le_div (sub_pos.mpr hr)).mpr (by linarith [hx.2])),one_mul]

lemma panel_le (a b l r x : ℝ) : |panel a b l r x| ≤ 1 := by
  unfold panel
  rw [abs_of_nonneg (mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))]
  exact (mul_le_of_le_one_left (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _)

theorem gate (ha : 0 < a) (hb : b < period) (hl : a < l) (hr : r < b) (hlr : l < r) :
    ∃ F B, Gate F B ∧ (∀ x ∈ Icc l r, F =ᶠ[𝓝 x] fun _ => 1) ∧
      ∀ x ∈ arc, x ∉ Icc a b → F x = 0 := by
  let p := (a+l)/2
  let q := (b+r)/2
  have hp : a < p := by unfold p; linarith
  have hq : q < b := by unfold q; linarith
  let F := panel a b p q
  have hf : ∀ x, x ∉ Icc a b → F x = 0 := fun _ hx => panel_zero hp hq hx
  have hw : AngularCut.Window (wrap F) :=
    ⟨smooth ha hb (by linarith) (panel_smooth ..) hf,periodic _⟩
  obtain ⟨B,hB,hd⟩ := hw.first.bounded
  refine ⟨wrap F,B,⟨hw,fun x => panel_le _ _ _ _ _,hB,hd⟩,?_,?_⟩
  · intro x hx
    have hx' : x ∈ arc := ⟨by linarith [hx.1],by linarith [hx.2]⟩
    apply (wraps ha hb (by linarith) hf hx').trans
    filter_upwards [Ioo_mem_nhds (show p < x by unfold p; linarith [hx.1])
      (show x < q by unfold q; linarith [hx.2])] with y hy
    exact panel_one hp hq (Ioo_subset_Icc_self hy)
  exact fun x hx h => (wraps ha hb (by linarith) hf hx).eq_of_nhds.trans (hf x h)

end Corner.ArcTest
