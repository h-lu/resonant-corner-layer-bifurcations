module
public import Resonant.Branches.Peak

@[expose] public noncomputable section
namespace Corner.Turning
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
variable {f g : Line} {r d e c a b l u x y t : ℝ}


namespace Shape
variable (h : Shape f r d e) (hp : Peak f r b)
include h hp

lemma slopes (ht : |t| ≤ r) :
    (t < b → 0 < deriv f t) ∧ (b < t → deriv f t < 0) := by
  have hf := (h.drop ht hp.inside.le).trans
    (sub_le_self _ (mul_nonneg (by positivity) (sq_nonneg _)))
  constructor
  · intro he
    by_contra! hh
    linarith only [hf,hp.strict t ht he.ne,
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr he.le) hh]
  · intro he
    by_contra! hh
    linarith only [hf,hp.strict t ht he.ne',
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he.le) hh]

lemma rise : StrictMonoOn f (Icc (-r) b) := by
  have hs : Icc (-r) b ⊆ Icc (-r) r := Icc_subset_Icc_right (abs_lt.mp hp.inside).2.le
  apply strictMonoOn_of_deriv_pos (convex_Icc ..) (h.continuous.mono hs)
  intro t ht
  rw [interior_Icc] at ht
  exact (h.slopes hp (abs_le.mpr (hs (Ioo_subset_Icc_self ht)))).1 ht.2

lemma fall : StrictAntiOn f (Icc b r) := by
  have hs : Icc b r ⊆ Icc (-r) r := Icc_subset_Icc_left (abs_lt.mp hp.inside).1.le
  apply strictAntiOn_of_deriv_neg (convex_Icc ..) (h.continuous.mono hs)
  intro t ht
  rw [interior_Icc] at ht
  exact (h.slopes hp (abs_le.mpr (hs (Ioo_subset_Icc_self ht)))).2 ht.1

lemma gap (hb : 0 < f b) : ∃ l u, GapEnds f r l u ∧ l < b ∧ b < u := by
  have hl := (abs_lt.mp hp.inside).1
  have hr := (abs_lt.mp hp.inside).2
  have h₁ : Icc (-r) b ⊆ Icc (-r) r := Icc_subset_Icc_right hr.le
  have h₂ : Icc b r ⊆ Icc (-r) r := Icc_subset_Icc_left hl.le
  obtain ⟨l,hl',hel⟩ := intermediate_value_Ioo hl.le (h.continuous.mono h₁)
    (show (0:ℝ) ∈ Ioo (f (-r)) (f b) from ⟨h.left,hb⟩)
  obtain ⟨u,hu',heu⟩ := intermediate_value_Ioo' hr.le (h.continuous.mono h₂)
    (show (0:ℝ) ∈ Ioo (f r) (f b) from ⟨h.right,hb⟩)
  have hli := Ioo_subset_Icc_self hl'
  have hui := Ioo_subset_Icc_self hu'
  refine ⟨l,u,⟨hl'.1,hl'.2.trans hu'.1,hu'.2,hel,heu,
    (h.slopes hp (abs_le.mpr (h₁ hli))).1 hl'.2,
    (h.slopes hp (abs_le.mpr (h₂ hui))).2 hu'.1,?_,?_⟩,hl'.2,hu'.1⟩
  · intro t ht
    rcases le_total t b with hh|hh
    · exact hel ▸ h.rise hp hli ⟨(hl'.1.trans ht.1).le,hh⟩ ht.1
    exact heu ▸ h.fall hp ⟨hh,(ht.2.trans hu'.2).le⟩ hui ht.2
  intro t ht hx
  rcases hx with he|he
  · exact hel ▸ h.rise hp ⟨(abs_le.mp ht).1,(he.trans hl'.2).le⟩ hli he
  exact heu ▸ h.fall hp hui ⟨(hu'.1.trans he).le,(abs_le.mp ht).2⟩ he

end Shape
end Corner.Turning
