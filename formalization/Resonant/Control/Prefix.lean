module
public import Resonant.PulseChart.Bounds
public import Mathlib.Analysis.Normed.Module.HahnBanach

@[expose] public noncomputable section
namespace Corner.Control
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 420000
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {F G : Controls → X} {A : Controls → X →L[ℝ] Y} {U : Controls → Y}
  {a b c C K L h : ℝ} {H : ℕ → ℝ} {n i : ℕ}
  {f g : ℕ → Controls → X} {u : ℕ → Controls → Y} {T : ℕ → Controls → X →L[ℝ] Y}
open Pulse Directional
variable {r s : Controls} {t x y q p : ℝ} {I : Set ℝ} {hh : Down H}

lemma Bound.estimate (hf : Bound F a) (hr : Box r) (hs : Box s) :
    ‖F r - F s‖ ≤ a * gap r s := by
  obtain ⟨L,hL,he⟩ := exists_dual_vector'' ℝ (F r - F s)
  have hz := Pulse.estimate (Bound.real.mp (hf.map L)) hr hs
  change L (F r - F s) = ‖F r - F s‖ at he
  rw [← map_sub,he,abs_of_nonneg (norm_nonneg _)] at hz
  exact hz.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hf.nonneg hL)
    (gap_nonneg hr hs))

/-- The first i entries come from s, the rest stay at r. -/
def splice (i : ℕ) (r s : Controls) : Controls := fun j => if j < i then s j else r j

lemma splice_box (i : ℕ) (hr : Box r) (hs : Box s) : Box (splice i r s) := by
  intro j
  unfold splice
  split
  · exact hs j
  · exact hr j

lemma splice_cont (i : ℕ) (r : Controls) : Continuous (splice i r) := by
  apply continuous_pi
  intro j
  by_cases h : j < i
  · simpa only [splice,ite_eq_left h] using (continuous_apply j : Continuous (fun s : Controls => s j))
  simp only [splice,ite_eq_right h]
  exact continuous_const

lemma gap_splice (i : ℕ) (r s : Controls) :
    gap (splice i r s) r ≤ ∑ j ∈ Finset.range i, ‖s j - r j‖ := by
  apply ciSup_le
  intro j
  simp only [splice]
  split
  · rename_i h
    exact Finset.single_le_sum (f := fun j => ‖s j - r j‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_range.mpr h)
  rw [sub_self,norm_zero]
  exact Finset.sum_nonneg fun _ _ => norm_nonneg _

lemma Bound.finite (hf : Bound F a) (i : ℕ) (hr : Box r) :
    Tendsto (F ∘ splice i r) (𝓝[cubeSet] r) (𝓝 (F r)) := by
  let g := fun s : Controls => ∑ j ∈ Finset.range i, ‖s j - r j‖
  have hg : Continuous g := continuous_finsetSum _ fun j _ =>
    ((continuous_apply j).sub continuous_const).norm
  have ht := ((hg.tendsto r).mono_left (nhdsWithin_le_nhds (s := cubeSet))).const_mul a
  rw [show g r = 0 by simp [g],mul_zero] at ht
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero_norm' ?_ ht)
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact (hf.estimate (splice_box i hr hs) hr).trans
    (mul_le_mul_of_nonneg_left (gap_splice i r s) hf.nonneg)



lemma Bound.with_tail (hf : Bound F a) (hg : ContinuousOn G cubeSet)
    (he : ∀ r s, Box r → Box s → (∀ j < i, r j = s j) → F r - G r = F s - G s) :
    ContinuousOn F cubeSet := by
  intro r hr
  have ht : Tendsto (splice i r) (𝓝[cubeSet] r) (𝓝[cubeSet] r) := by
    have hc := ((splice_cont i r).continuousWithinAt (s := cubeSet) (x := r)).tendsto
    rw [show splice i r r = r from funext fun _ => by simp [splice]] at hc
    exact tendsto_nhdsWithin_iff.mpr ⟨hc,Eventually.mono self_mem_nhdsWithin
      (fun _ hs => splice_box i hr hs)⟩
  have hu := ((hf.finite i hr).sub ((hg r hr).tendsto.comp ht)).add (hg r hr).tendsto
  rw [sub_add_cancel] at hu
  refine hu.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (congrArg (· + G s) (he _ _ (splice_box i hr hs) hs
    (fun j hj => by simp [splice,hj]))).trans (sub_add_cancel ..)

lemma Bound.prefix_cont (hf : Bound F a)
    (he : ∀ r s, Box r → Box s → (∀ j < i, r j = s j) → F r = F s) :
    ContinuousOn F cubeSet :=
  hf.with_tail (i := i) (continuousOn_const (c := (0:X))) (fun r s hr hs h => by rw [he r s hr hs h])


end Corner.Control
