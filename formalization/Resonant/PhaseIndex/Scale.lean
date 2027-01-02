module
public import Resonant.PhaseIndex.Form

@[expose] public noncomputable section
namespace Corner.PhaseIndex
open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
open MovingJet RadialJet BlockSpeed
variable {k n m j l : ℕ} {x y u w : E k} {Φ Ψ : E k → ℝ} {F G Q : E k → E k}
    {a b c d s t r A B C H ε δ η ρ p : ℝ} {J K : E k →L[ℝ] E k} {tor : Bool}
open Module Reduce
variable {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  {L : E m →L[ℝ] E m} {M : E n →L[ℝ] E n} {q i : ℕ}

lemma sym_smul (hs : Sym J) (c : ℝ) : Sym (c • J) := by
  intro x y
  change ⟪c • J x,y⟫ = ⟪x,c • J y⟫
  rw [real_inner_smul_left,real_inner_smul_right]
  exact congrArg (c * ·) (hs x y)

lemma scale (h : FiniteInertia J n m) (hc : 0 < c) : FiniteInertia (c • J) n m := by
  obtain ⟨hs,rfl,rfl⟩ := get h
  have H := sym_smul hs c
  have hi : index H = index hs := by
    apply le_antisymm
    · refine (upper H (Negative.read hs) ?_).trans_eq (Negative.rank hs)
      intro z hz
      change 0 ≤ ⟪c • J z,z⟫
      rw [real_inner_smul_left]
      exact mul_nonneg hc.le (Negative.nonnegative hs z hz)
    · refine (Negative.rank hs).symm.trans_le (lower H (Negative.write hs) ?_)
      intro z hz
      change ⟪c • J _,_⟫ < 0
      rw [real_inner_smul_left]
      exact mul_neg_of_pos_of_neg hc (Negative.negative hs hz)
  have hk : LinearMap.ker (c • J).toLinearMap = LinearMap.ker J.toLinearMap := by
    ext z
    change (c • J z = 0) ↔ (J z = 0)
    simp [hc.ne']
  have he : nullity (c • J) = nullity J := by rw [nullity,hk,nullity]
  rw [← hi,← he]
  exact inertia H

lemma scale_iff (hc : 0 < c) : FiniteInertia (c • J) n m ↔ FiniteInertia J n m := by
  refine ⟨fun h => ?_,fun h => scale h hc⟩
  have he := scale h (inv_pos.mpr hc)
  rwa [inv_smul_smul₀ hc.ne'] at he

lemma regular (h : ∀ z, J z = 0 → z = 0) : nullity J = 0 := by
  have h₀ : LinearMap.ker J.toLinearMap = ⊥ := by
    refine bot_unique fun z hz => ?_
    exact h z hz
  simp [nullity,h₀]

lemma positive (hs : Sym J) (hp : ∀ z, z ≠ 0 → 0 < ⟪J z,z⟫) :
    FiniteInertia J 0 0 := by
  have hi : index hs = 0 := by
    refine Nat.eq_zero_of_le_zero ((upper hs (0 : E k →ₗ[ℝ] E 0) ?_).trans_eq (Negative.dim _))
    intro z _
    by_cases hz : z = 0
    · simp [hz]
    exact (hp z hz).le
  have hu := regular (J := J) fun z hz => by_contra fun he => by
    simpa [hz] using hp z he
  exact ⟨hs,Negative.dim k,hi,hu⟩

lemma negative (hs : Sym J) (hn : ∀ z, z ≠ 0 → ⟪J z,z⟫ < 0) :
    FiniteInertia J k 0 := by
  have hi : index hs = k :=
    le_antisymm ((upper hs (LinearMap.id) (by simp)).trans_eq (Negative.dim _))
      ((Negative.dim k).symm.trans_le (lower hs LinearMap.id hn))
  have hu := regular (J := J) fun z hz => by_contra fun he => by
    simpa [hz] using hn z he
  exact ⟨hs,Negative.dim k,hi,hu⟩

end Corner.PhaseIndex
