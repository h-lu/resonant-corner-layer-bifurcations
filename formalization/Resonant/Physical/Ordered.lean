module
public import Resonant.Physical.Count
public import Resonant.Physical.Inertia
public import Resonant.Physical.Approx

/-! One-based eigenvalue indexing with ties, and comparison of the two
genuinely different definitions of the negative index and nullity. -/
public noncomputable section
namespace Corner.Physical
open MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace
set_option autoImplicit false
variable {N : ℕ} {d : Data N} {b : Field N} {U : Family N} {h l : ℝ} {c : Line}
  {s : Setup d U h b c} {e g : ℕ → Field N}

lemma count_mono {f : Field N} {S T : Set ℝ} {n m : ℕ} (hs : S ⊆ T)
    (h₁ : Count d h f S n) (h₂ : Count d h f T m) : n ≤ m := by
  obtain ⟨a,u,ha,hu⟩ := h₁.1
  exact h₂.2 ⟨a,u,fun i => ⟨hs (ha i).1,(ha i).2⟩,hu⟩

lemma ordered_unique {f : Field N} {i : ℕ} {l₁ l₂ : ℝ}
    (h₁ : Ordered d h f i l₁) (h₂ : Ordered d h f i l₂) : l₁ = l₂ := by
  obtain ⟨_,_,_,g₁,g₂,g₃,g₄⟩ := h₂
  obtain ⟨_,_,_,h₁,h₂,h₃,h₄⟩ := h₁
  rcases lt_trichotomy l₁ l₂ with h|h|h
  · exact (g₃.not_ge (h₄.trans (count_mono (Iic_subset_Iio.mpr h) h₂ g₁))).elim
  · exact h
  · exact (h₃.not_ge (g₄.trans (count_mono (Iic_subset_Iio.mpr h) g₂ h₁))).elim

namespace Expansion

lemma ordered {p : Setup d U h 1 1} (A : Expansion p)
    (he : ∀ i, WMode d U 1 1 h (A.val i) (e i))
    (ho : ∀ i j, i ≠ j → weighted d 1 1 h (e i) (e j) = 0)
    (i : ℕ) : Ordered d h (U h) (i+1) (A.val i) := by
  refine ⟨⟨e i,mode_iff.mpr (he i)⟩,_,_,count_iff _ _ |>.mpr (A.count bddAbove_Iio he ho),
    count_iff _ _ |>.mpr (A.count bddAbove_Iic he ho),?_,?_⟩
  · have hs : A.val ⁻¹' Iio (A.val i) ⊆ Iio i := fun j hj =>
      lt_of_not_ge (fun h => (not_lt.mpr (A.mono h)) hj)
    simpa using Nat.lt_succ_of_le (Set.ncard_le_ncard hs (finite_Iio i))
  · have hs : Iic i ⊆ A.val ⁻¹' Iic (A.val i) := fun _ hj => A.mono hj
    simpa using Set.ncard_le_ncard hs (A.finite bddAbove_Iic)

lemma unique_ordered {p : Setup d U h 1 1} (A : Expansion p)
    (he : ∀ i, WMode d U 1 1 h (A.val i) (e i))
    (ho : ∀ i j, i ≠ j → weighted d 1 1 h (e i) (e j) = 0)
    (i : ℕ) (hi : 0 < i) : ∃! l, Ordered d h (U h) i l := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  exact ⟨A.val k,A.ordered he ho k,fun _ h => ordered_unique h (A.ordered he ho k)⟩

lemma inertia (A : Expansion s) (D : Expansion s.plain)
    (he : ∀ i, WMode d U b c h (A.val i) (e i))
    (ho : ∀ i j, i ≠ j → weighted d b c h (e i) (e j) = 0)
    (hg : ∀ i, WMode d U 1 1 h (D.val i) (g i))
    (hq : ∀ i j, i ≠ j → weighted d 1 1 h (g i) (g j) = 0) :
    ∃ n z, Inertia d h (U h) n z ∧ WCount d U b c h (Iio 0) n ∧ WCount d U b c h {0} z := by
  refine ⟨_,_,⟨?_,?_⟩,A.count bddAbove_Iio he ho,A.count (bddAbove_singleton (a := 0)) he ho⟩
  · rw [count_iff,A.neg_eq D]
    exact D.count bddAbove_Iio hg hq
  · rw [count_iff,A.zero_eq D]
    exact D.count bddAbove_singleton hg hq

end Expansion
end Corner.Physical
