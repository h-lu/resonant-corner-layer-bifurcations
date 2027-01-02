module
public import Waves.Cells

/-! Even extension with zero Neumann data. Smoothness follows by bootstrapping
the original line equation on the entire real line. -/
public noncomputable section
namespace Tangential

open Filter Set
open scoped Topology ContDiff

lemma join_deriv {f g h : Line} (hl : ∀ t, t ≤ 0 → h t = f t)
    (hr : ∀ t, 0 ≤ t → h t = g t) {t b : ℝ}
    (hfl : t ≤ 0 → HasDerivAt f b t) (hgr : 0 ≤ t → HasDerivAt g b t) : HasDerivAt h b t := by
  rcases lt_trichotomy t 0 with ht|rfl|ht
  · exact (hfl ht.le).congr_of_eventuallyEq
      ((eventually_lt_nhds ht).mono fun s hs => hl s hs.le)
  · have h1 : HasDerivWithinAt h b (Iic 0) 0 :=
      (hfl le_rfl).hasDerivWithinAt.congr hl (hl _ le_rfl)
    have h2 : HasDerivWithinAt h b (Ici 0) 0 :=
      (hgr le_rfl).hasDerivWithinAt.congr hr (hr _ le_rfl)
    simpa only [Iic_union_Ici,hasDerivWithinAt_univ] using h1.union h2
  · exact (hgr ht.le).congr_of_eventuallyEq
      ((eventually_gt_nhds ht).mono fun s hs => hr s hs.le)

lemma even_extension {u v g : Line} (hz : v 0 = 0)
    (h1 : ∀ t, 0 ≤ t → HasDerivAt u (v t) t)
    (h2 : ∀ t, 0 ≤ t → HasDerivAt v (g t) t) :
    let w := fun s : ℝ => u |s|
    (∀ s, DifferentiableAt ℝ w s) ∧
    (∀ s, 0 ≤ s → deriv w s = v s) ∧
    ∀ s, HasDerivAt (deriv w) (g |s|) s := by
  intro w
  let d := fun s : ℝ => if 0 ≤ s then v s else -v (-s)
  have hl : ∀ t, t ≤ 0 → d t = -v (-t) := by
    intro t ht
    rcases ht.eq_or_lt with rfl|ht
    · simp [d,hz]
    · exact ite_eq_right (not_le.mpr ht)
  have hr : ∀ t, 0 ≤ t → d t = v t := fun t ht => ite_eq_left ht
  have hw : ∀ s, HasDerivAt w (d s) s := by
    intro s
    refine join_deriv (f := fun t => u (-t)) (g := u)
      (fun t ht => by simp [w,abs_of_nonpos ht])
      (fun t ht => by simp [w,abs_of_nonneg ht]) ?_ ?_
    · intro hs
      rw [hl s hs]
      simpa [Function.comp_def] using
        (h1 (-s) (neg_nonneg.mpr hs)).comp s (hasDerivAt_id' s).neg
    · intro hs
      rw [hr s hs]
      exact h1 _ hs
  have he : deriv w = d := funext fun s => (hw s).deriv
  rw [he]
  refine ⟨fun s => (hw s).differentiableAt,hr,fun s => join_deriv hl hr ?_ ?_⟩
  · intro hs
    rw [abs_of_nonpos hs]
    simpa [Function.comp_def] using!
      ((h2 (-s) (neg_nonneg.mpr hs)).comp s (hasDerivAt_id' s).neg).neg
  · intro hs
    rw [abs_of_nonneg hs]
    exact h2 _ hs

lemma smooth_system {u v : Line} (h1 : ∀ t, HasDerivAt u (v t) t)
    (h2 : ∀ t, HasDerivAt v (u t ^ 2 - t ^ 2) t) : ContDiff ℝ ∞ u := by
  have hd : Differentiable ℝ u := fun t => (h1 t).differentiableAt
  have he : Differentiable ℝ v := fun t => (h2 t).differentiableAt
  have hdu : deriv u = v := funext fun t => (h1 t).deriv
  have hdv : deriv v = fun t => u t ^ 2 - t ^ 2 := funext fun t => (h2 t).deriv
  have h : ∀ n : ℕ, ContDiff ℝ n u ∧ ContDiff ℝ n v := by
    intro n
    induction n with
    | zero => simp [hd.continuous,he.continuous]
    | succ n ih =>
      rw [Nat.cast_succ,contDiff_succ_iff_deriv,contDiff_succ_iff_deriv,hdu,hdv]
      exact ⟨⟨hd,by simp,ih.2⟩,he,by simp,(ih.1.pow 2).sub (contDiff_id.pow 2)⟩
  exact contDiff_infty.mpr fun n => (h n).1

lemma MatchedLine.smooth {u : Line} (hu : MatchedLine u) : ContDiff ℝ ∞ u := by
  have hd := hu.1.differentiable (by decide)
  have he := (show ContDiff ℝ 1 (deriv u) from (show ContDiff ℝ (1+1) u from hu.1).deriv').differentiable (by decide)
  refine smooth_system (v := deriv u) (fun t => (hd t).hasDerivAt) (fun t => ?_)
  rw [← show deriv (deriv u) t = u t^2 - t^2 by linarith [hu.2.1 t]]
  exact (he t).hasDerivAt

end Tangential

