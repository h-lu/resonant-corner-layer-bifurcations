module
public import Resonant.RootMotion.Threshold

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

lemma positive_off (hs : Sym J) (x : E k)
    (ho : (LinearMap.ker J.toLinearMap).orthogonalProjectionOnto x = 0)
    (hx : x ≠ 0) (hz : Negative.read hs x = 0) : 0 < ⟪J x,x⟫ := by
  let e := Negative.axis hs
  let L := hs.eigenvalues (Negative.dim k)
  have ha (i : Fin k) : ⟪J x,e i⟫ * ⟪e i,x⟫ = L i * ⟪e i,x⟫^2 := by
    have he : ⟪J x,e i⟫ = ⟪x,J (e i)⟫ := hs _ _
    rw [he,Negative.eig,real_inner_smul_right,real_inner_comm x,mul_assoc,← sq]
  have hb (i : Fin k) (hi : ⟪e i,x⟫ ≠ 0) : 0 < L i := by
    rcases lt_trichotomy (L i) 0 with hn|hn|hn
    · exact False.elim (hi (congrFun hz ⟨i,hn⟩))
    · have hg : e i ∈ LinearMap.ker J.toLinearMap := by
        change J (e i) = 0
        rw [Negative.eig,show hs.eigenvalues (Negative.dim k) i = 0 from hn,zero_smul]
      exact False.elim (hi ((Submodule.orthogonalProjectionOnto_eq_zero_iff.mp ho) _ hg))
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

lemma adjacent (h : FiniteInertia J n m) :
    ∀ᶠ K in 𝓝 J, ∀ i j, FiniteInertia K i j → n ≤ i ∧ i ≤ n + m := by
  obtain ⟨hs,rfl,rfl⟩ := PhaseIndex.get h
  let D := (Negative.read hs).prod (LinearMap.ker J.toLinearMap).orthogonalProjectionOnto.toLinearMap
  have ha := robust (J := J) (c := -1) (Negative.write hs) ⊤
    (fun _ _ hv => by simpa using Negative.negative hs hv)
  have hb := robust (J := J) (c := 1) (LinearMap.id : E k →ₗ[ℝ] E k)
    (LinearMap.ker D) (fun u hu hne => by
      have he : D u = 0 := hu
      simpa using positive_off hs u (congrArg Prod.snd he) hne (congrArg Prod.fst he))
  filter_upwards [ha,hb] with K h₁ h₂ i j hk
  obtain ⟨ht,rfl,_⟩ := PhaseIndex.get hk
  constructor
  · refine (Negative.rank hs).symm.trans_le (PhaseIndex.lower ht (Negative.write hs) ?_)
    intro z hz
    simpa using h₁ z (Submodule.mem_top) hz
  refine (PhaseIndex.upper ht D ?_).trans_eq ?_
  · intro z hz
    by_cases h : z = 0
    · simp [h]
    simpa using (h₂ z hz h).le
  rw [Module.finrank_prod, Negative.rank]
  rfl

lemma Slice.nearby_index (hs : Slice F r t) (he : affects F r n t x)
    (hi : FiniteInertia (fderiv ℝ (F t) x) i j) : i ≤ n ∧ n ≤ i + j := by
  obtain ⟨p,⟨_,l,hl⟩,hp⟩ := (he.2.2.and_eventually
    ((partial_cont (hs.smooth x he.1.1)).continuousAt.eventually (adjacent hi))).exists
  exact hp n l hl

lemma Slice.collision (hs : Slice F r t) (he : affects F r n t x)
    (he' : affects F r m t x) (hi : FiniteInertia (fderiv ℝ (F t) x) i 1) : n ≤ m + 1 :=
  (hs.nearby_index he hi).2.trans (Nat.add_le_add_right (hs.nearby_index he' hi).1 1)

end Corner.RootMotion
