module
public import Resonant.PhaseCount.Third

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

def piece (P : PhaseEnergy) (i : Fin 3) : Set Angles :=
  Sigma.mk i '' crit (P i)

lemma disjoint (P : PhaseEnergy) {i j : Fin 3} (h : i ≠ j) :
    Disjoint (piece P i) (piece P j) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x,_,rfl⟩ ⟨y,_,he⟩
  exact h (congrArg Sigma.fst he).symm

lemma eligible (ht : t < 0) (h : 0 < B+C) (i : Fin 3) :
    piece P i ⊆ {z | Critical true t B C P z} := by
  rintro _ ⟨x,⟨hx,hg⟩,rfl⟩
  refine ⟨?_,hx,hg⟩
  simp [Active,ht,mul_neg_of_neg_of_pos ht h]

lemma from_phases (hp : OnPhases P) (i : Fin 3) : Energy (P i) :=
  ⟨(hp i).1,(hp i).2⟩

lemma card (P : PhaseEnergy) (i : Fin 3) :
    (piece P i).ncard = (crit (P i)).ncard :=
  (sigma_mk_injective.injOn).ncard_image

theorem seven (hp : OnPhases P) (ht : t < 0) (h : 0 < B+C)
    (hf : {z | Critical true t B C P z}.Finite) :
    7 ≤ {z | Critical true t B C P z}.ncard := by
  have hi (i : Fin 3) := hf.subset (eligible ht h i)
  have hg (i : Fin 3) : (crit (P i)).Finite :=
    (finite_image_iff (f := fun x => (⟨i,x⟩ : Angles))
      (by intro x hx y hy he; simpa using he)).mp (hi i)
  have h₁ : 2 ≤ (piece P 0).ncard := by
    rw [card]; exact (from_phases hp 0).two (hg _) (by decide)
  have h₂ : 2 ≤ (piece P 1).ncard := by
    rw [card]; exact (from_phases hp 1).two (hg _) (by decide)
  have h₃ : 3 ≤ (piece P 2).ncard := by
    rw [card]; exact three (from_phases hp 2) (hg _)
  have hd : Disjoint (piece P 0 ∪ piece P 1) (piece P 2) :=
    disjoint_union_left.mpr ⟨disjoint _ (by decide),disjoint _ (by decide)⟩
  apply le_trans _ (ncard_le_ncard (union_subset (union_subset (eligible ht h 0)
    (eligible ht h 1)) (eligible ht h 2)) hf)
  rw [ncard_union_eq hd ((hi _).union (hi _)) (hi _),
    ncard_union_eq (disjoint _ (by decide)) (hi _) (hi _)]
  omega

end Corner.PhaseCount
