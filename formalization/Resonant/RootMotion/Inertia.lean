module
public import Resonant.PhaseIndex.Form

@[expose] public noncomputable section
namespace Corner.RootMotion
open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {N k n m j l i o : ℕ} {x y u w : E k} {Φ Ψ : E k → ℝ} {F G : ℝ → E k → E k}
    {a b c s t r A B C H ε δ η ρ p θ T : ℝ} {J K : E k →L[ℝ] E k} {tor : Bool}
    {d : Data N} {f g : Field N} {U : Family N} {χ : ClusterChart N k}
open Module Reduce
open PhaseIndex (Sym index nullity)

lemma unique (h : FiniteInertia J n m) (h' : FiniteInertia J i j) : n = i ∧ m = j := by
  obtain ⟨_,rfl,rfl⟩ := PhaseIndex.get h
  obtain ⟨_,rfl,rfl⟩ := PhaseIndex.get h'
  exact ⟨rfl,rfl⟩

lemma bound (h : FiniteInertia J n m) : n ≤ k := by
  obtain ⟨hs,rfl,_⟩ := PhaseIndex.get h
  exact (Set.ncard_le_ncard (subset_univ (Negative.indices hs))).trans_eq (by simp)

lemma injective (h : FiniteInertia J n 0) : Function.Injective J := by
  obtain ⟨hs,_,he⟩ := PhaseIndex.get h
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp he)

lemma bijective (h : FiniteInertia J n 0) : Function.Bijective J :=
  ⟨injective h,(LinearMap.injective_iff_surjective (f := J.toLinearMap)).mp (injective h)⟩

lemma positive (hs : Sym J) (hinj : Function.Injective J) (x : E k)
    (hx : x ≠ 0) (hz : Negative.read hs x = 0) : 0 < ⟪J x,x⟫ := by
  let e := Negative.axis hs
  let L := hs.eigenvalues (Negative.dim k)
  have ha (i : Fin k) : ⟪J x,e i⟫ * ⟪e i,x⟫ = L i * ⟪e i,x⟫^2 := by
    have he : ⟪J x,e i⟫ = ⟪x,J (e i)⟫ := hs _ _
    rw [he,Negative.eig,real_inner_smul_right,real_inner_comm x,mul_assoc,← sq]
  have hb (i : Fin k) (hi : ⟪e i,x⟫ ≠ 0) : 0 < L i := by
    rcases lt_trichotomy (L i) 0 with hn|hn|hn
    · exact False.elim (hi (congrFun hz ⟨i,hn⟩))
    · have hg : e i = 0 := hinj (by
        rw [map_zero,Negative.eig,show hs.eigenvalues (Negative.dim k) i = 0 from hn,zero_smul])
      exact False.elim (hi (by rw [hg,inner_zero_left]))
    exact hn
  have hc : ∃ i, ⟪e i,x⟫ ≠ 0 := by
    by_contra! h
    exact hx (by simpa [h] using (e.sum_repr' x).symm)
  obtain ⟨i,hi⟩ := hc
  rw [← e.sum_inner_mul_inner]
  simp_rw [ha]
  apply Finset.sum_pos' _ ⟨i,Finset.mem_univ _,mul_pos (hb i hi) (sq_pos_of_ne_zero hi)⟩
  intro j _
  by_cases hj : ⟪e j,x⟫ = 0
  · simp [hj]
  exact (mul_pos (hb j hj) (sq_pos_of_ne_zero hj)).le

end Corner.RootMotion
