module
public import Resonant.PhaseIndex.Scale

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
variable {D : (E m × E n) ≃ₗ[ℝ] E k}

def Split (D : (E m × E n) ≃ₗ[ℝ] E k) (J : E k →L[ℝ] E k)
    (L : E m →L[ℝ] E m) (M : E n →L[ℝ] E n) :=
  ∀ y z, ⟪J (D y),D z⟫ = ⟪L y.1,z.1⟫ + ⟪M y.2,z.2⟫

lemma nonpos (hs : Sym J) (u : Negative.Dom hs) :
    ⟪J (Negative.write hs u),Negative.write hs u⟫ ≤ 0 := by
  by_cases hu : u = 0
  · simp [hu]
  exact (Negative.negative hs hu).le

lemma sum_neg (hL : Sym L) (hM : Sym M) (u : Negative.Dom hL × Negative.Dom hM)
    (hu : u ≠ 0) :
    ⟪L (Negative.write hL u.1),Negative.write hL u.1⟫ +
      ⟪M (Negative.write hM u.2),Negative.write hM u.2⟫ < 0 := by
  by_cases h₁ : u.1 = 0
  · exact add_neg_of_nonpos_of_neg (nonpos ..)
      (Negative.negative _ (fun h₂ => hu (Prod.ext h₁ h₂)))
  exact add_neg_of_neg_of_nonpos (Negative.negative _ h₁) (nonpos ..)

lemma Split.index_add (h : Split D J L M) (hJ : Sym J) (hL : Sym L) (hM : Sym M) :
    index hJ = index hL + index hM := by
  have hd : finrank ℝ (Negative.Dom hL × Negative.Dom hM) = index hL + index hM := by
    rw [finrank_prod,Negative.rank,Negative.rank]
    rfl
  rw [← hd]
  apply le_antisymm
  · let R := ((Negative.read hL).prodMap (Negative.read hM)).comp D.symm.toLinearMap
    apply upper hJ R
    intro x hx
    have h₁ : Negative.read hL (D.symm x).1 = 0 := congrArg Prod.fst hx
    have h₂ : Negative.read hM (D.symm x).2 = 0 := congrArg Prod.snd hx
    have he := h (D.symm x) (D.symm x)
    rw [D.apply_symm_apply] at he
    rw [he]
    exact add_nonneg (Negative.nonnegative hL _ h₁) (Negative.nonnegative hM _ h₂)
  · let W := D.toLinearMap.comp ((Negative.write hL).prodMap (Negative.write hM))
    apply lower hJ W
    intro u hu
    change ⟪J (D _),D _⟫ < 0
    rw [h]
    exact sum_neg hL hM u hu

end Corner.PhaseIndex
