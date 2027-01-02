module
public import Mathlib

/-! Self-contained statement of the supporting results below. The definitions
follow the corresponding Corner modules. Only the listed goals are open. -/
@[expose] public noncomputable section
namespace Corner
open Set Filter MeasureTheory Topology
open scoped ContDiff Classical InnerProductSpace
set_option autoImplicit false
variable {N : ℕ}

section -- Corner.Basic

abbrev E (N : ℕ) := EuclideanSpace ℝ (Fin N)
end

section -- Corner.Tools
section Sard
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z] [IsTopologicalAddGroup Z]
  [ContinuousSMul ℝ Z]

def PartialX (f : X × Z → Y) (z : X × Z) := fderiv ℝ (fun x => f (x,z.2)) z.1

def Slices (U : Set X) (V : Set Z) (f : X × Z → Y) :=
  ContinuousOn f (U ×ˢ V) ∧ ContinuousOn (PartialX f) (U ×ˢ V) ∧
  ∀ (k : ℕ) (L : E k →L[ℝ] Z) (a : Z), ∀ x ∈ U, ∀ b : E k, a+L b ∈ V →
    ContDiffAt ℝ ∞ (fun p : X × E k => f (p.1,a+L p.2)) (x,b)

def Selected (U : Set X) (V : Set Z) (f : X × Z → Y) (K : Z → Set X) :=
  (∀ a ∈ V, ∀ x ∈ K a, x ∈ U ∧ f (x,a) = 0) ∧
  ∀ a ∈ V, ∀ A : ℕ → Z, (∀ i, A i ∈ V) → Tendsto A atTop (𝓝 a) →
    ∀ u : ℕ → X, (∀ i, u i ∈ K (A i)) →
      ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ x ∈ K a, Tendsto (u ∘ s) atTop (𝓝 x)

def AugmentedOnto (f : X × Z → Y) (x : X) (a : Z) :=
  (PartialX f (x,a)).IsFredholm ∧
  (PartialX f (x,a)).range ⊔ Submodule.span ℝ
    (Set.range (fun v : Z => deriv (fun t : ℝ => f (x,a+t • v)) 0)) = ⊤

def RegularParameters (V : Set Z) (f : X × Z → Y) (K : Z → Set X) :=
  {a ∈ V | ∀ x ∈ K a, Function.Surjective (PartialX f (x,a))}
end Sard
end

/-- Lemma 9.3. Z is a complete metrizable locally convex real vector space. -/
theorem finiteSliceSard {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [TopologicalSpace.SeparableSpace X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [CompleteSpace Y] [AddCommGroup Z] [Module ℝ Z]
    [MetricSpace Z] [IsUniformAddGroup Z] [CompleteSpace Z] [ContinuousSMul ℝ Z]
    [LocallyConvexSpace ℝ Z] (U : Set X) (V : Set Z) (ho : IsOpen U) (hp : IsOpen V)
    (f : X × Z → Y) (K : Z → Set X) (hs : Slices U V f) (hk : Selected U V f K)
    (ht : ∀ a ∈ V, ∀ x ∈ K a, AugmentedOnto f x a) :
    IsOpen (RegularParameters V f K) ∧ V ⊆ closure (RegularParameters V f K) := by
  sorry

end Corner
