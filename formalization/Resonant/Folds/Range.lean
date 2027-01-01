module
public import Resonant.Folds.Fredholm

@[expose] public noncomputable section
namespace Corner.Folds
open Set Filter Topology Metric TopologicalSpace TauCeti
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {P Q R Z : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup R] [NormedSpace ℝ R]


omit [NormedSpace ℝ P] in
lemma prod_compact {f : P → Q} {g : P → R} (hf : IsCompactOperator f)
    (hg : IsCompactOperator g) : IsCompactOperator (fun x => (f x,g x)) := by
  have h := (hf.clm_comp (ContinuousLinearMap.inl ℝ Q R)).add
    (hg.clm_comp (ContinuousLinearMap.inr ℝ Q R))
  convert h using 1
  ext <;> simp

lemma smul_compact (β : P →L[ℝ] ℝ) (x : Q) :
    IsCompactOperator (fun p => β p • x) :=
  (isCompactOperator_of_locallyCompactSpace_dom β).clm_comp
    ((ContinuousLinearMap.id ℝ ℝ).smulRight x)

lemma onto_of_dual (T : P →L[ℝ] Q) (hT : T.IsFredholm) (g : Z → Q)
    (h : ∀ ℓ : Q →L[ℝ] ℝ, (∀ p, ℓ (T p) = 0) → (∀ z, ℓ (g z) = 0) → ∀ q, ℓ q = 0) :
    T.range ⊔ Submodule.span ℝ (range g) = ⊤ := by
  rw [← Submodule.dualAnnihilator_eq_bot_iff,eq_bot_iff]
  intro l hl
  rw [Submodule.mem_dualAnnihilator] at hl
  have h1 : T.range ≤ l.ker := fun x hx => hl x (Submodule.mem_sup_left hx)
  have h2 : ∀ z, l (g z) = 0 := fun z =>
    hl _ (Submodule.mem_sup_right (Submodule.subset_span (mem_range_self z)))
  have hc : IsClosed (T.range : Set Q) := hT.isClosed_range
  have := hT.finite_coker
  have hl' : Continuous l :=
    (T.range.liftQ l h1).continuous_of_finiteDimensional.comp T.range.mkQL.continuous
  exact show l = 0 from LinearMap.ext (h ⟨l,hl'⟩ (fun p => h1 ⟨p,rfl⟩) h2)

lemma injective_inv {T : P →L[ℝ] P} (hf : T.IsFredholm) (hi : T.index = 0)
    (hs : ∀ p, T p = 0 → p = 0) : T.IsInvertible := by
  have hin : Function.Injective T := (injective_iff_map_eq_zero T).mpr hs
  have := hf.finite_coker
  exact ContinuousLinearMap.isInvertible_iff_isFredholm_and_bijective.mpr
    ⟨hf,T.bijective_of_injective_of_index_eq_zero hin hi⟩


end Corner.Folds

