module
public import Resonant.PhaseCount.Cell

@[expose] public noncomputable section
namespace Corner.PhaseCount
open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {N k n m j l i o : ℕ} {x y u w : E k} {Φ Ψ : E k → ℝ} {F G : ℝ → E k → E k}
    {a b c s t r A B C H ε δ η ρ p θ T : ℝ} {J K : E k →L[ℝ] E k} {tor : Bool}
    {d : Data N} {f g : Field N} {U : Family N} {χ : ClusterChart N k}
variable {q : E k → ℝ} {i : Fin k} {j₀ : Fin 3} {P : PhaseEnergy}

lemma lower (h : ∀ y, q x ≤ q y) : gradient q x = 0 := by
  have he : IsLocalMin q x := Eventually.of_forall h
  simp [gradient,he.fderiv_eq_zero]

lemma upper (h : ∀ y, q y ≤ q x) : gradient q x = 0 := by
  have he : IsLocalMax q x := Eventually.of_forall h
  simp [gradient,he.fderiv_eq_zero]

lemma nonempty : (box k).Nonempty := ⟨_,cell_sub (rep_mem 0)⟩

lemma Energy.minimum (h : Energy q) : ∃ x ∈ crit q, ∀ y, q x ≤ q y := by
  obtain ⟨x,_,hx⟩ := compact_box.exists_isMinOn nonempty h.smooth.continuous.continuousOn
  have hl (y : E k) : q (rep x) ≤ q y := by
    rw [wrap h.periods,← wrap h.periods y]
    exact hx (cell_sub (rep_mem y))
  exact ⟨_,⟨rep_mem x,lower hl⟩,hl⟩

lemma Energy.maximum (h : Energy q) : ∃ x ∈ crit q, ∀ y, q y ≤ q x := by
  obtain ⟨x,_,hx⟩ := compact_box.exists_isMaxOn nonempty h.smooth.continuous.continuousOn
  have hl (y : E k) : q y ≤ q (rep x) := by
    rw [wrap h.periods,← wrap h.periods y]
    exact hx (cell_sub (rep_mem y))
  exact ⟨_,⟨rep_mem x,upper hl⟩,hl⟩

lemma Energy.avoid (h : Energy q) (hf : (crit q).Finite) (i : Fin k) :
    ∃ a ∈ Ico (0:ℝ) period, ∀ x : E k, turn (x i) = a → gradient q x ≠ 0 := by
  obtain ⟨a,ha,hn⟩ := (Set.Ico_infinite pos).exists_notMem_finite (hf.image fun x => x i)
  refine ⟨a,ha,fun x he hz => hn ⟨rep x,⟨rep_mem x,?_⟩,he⟩⟩
  exact (gradient_rep h.periods x).trans hz

lemma distinct (hl : ∀ z, q x ≤ q z) (hu : ∀ z, q z ≤ q y)
    (hz : ∃ z, gradient q z ≠ 0) : x ≠ y := by
  rintro rfl
  obtain ⟨z,hz⟩ := hz
  exact hz (lower (fun w => (hu z).trans (hl w)))

lemma Energy.two (h : Energy q) (hf : (crit q).Finite) (hk : 0 < k) :
    2 ≤ (crit q).ncard := by
  obtain ⟨x,hx,hl⟩ := h.minimum
  obtain ⟨y,hy,hu⟩ := h.maximum
  let i : Fin k := ⟨0,hk⟩
  obtain ⟨a,ha,hn⟩ := h.avoid hf i
  have hne := distinct hl hu ⟨EuclideanSpace.single i a,hn _ (by simpa using turn_eq ha)⟩
  rw [← ncard_pair hne]
  exact ncard_le_ncard (insert_subset hx (singleton_subset_iff.mpr hy)) hf

end Corner.PhaseCount
