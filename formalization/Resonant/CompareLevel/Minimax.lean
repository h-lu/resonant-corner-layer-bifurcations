module
public import Resonant.TubeCost.Global
public import Resonant.Compare.Reduction

@[expose] public noncomputable section
namespace Corner.CompareLevel
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 470000
open Physical Outside
open SliceForm (tang tang_inner symmetry perp)
open Virial (divergence)
open Compression (window short)
variable {N n : ℕ} {d : Data N} {x y z e w : E N} {D : Set (E N)} {T : Collar d}
  {f g u p q V : Field N} {X Y : E N → E N} {χ η : Line} {v : Normal} {W : Coeff N}
  {r t a b c h C ε δ : ℝ} {i j m : ℕ}
open Surface (C2 Sheet grad energy form op)
variable {B : Sheet N} {ρ : Field N} {ξ ζ : B.space} {l ℓ : ℝ}
open TubeCost (Ready Params)
open TangentCost (trial)
open RayForm (amplitude)
variable {P : Params} {U : Family N} {τ : Collar B.d}
  {u₁ u₂ : Space B.hd} {k : ℕ}

section Linear
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {R : X → Y → Prop}

structure Compatible (R : X → Y → Prop) : Prop where
  zero : R 0 0
  add : ∀ {x y x' y'}, R x y → R x' y' → R (x+x') (y+y')
  smul : ∀ {x y}, R x y → ∀ c : ℝ, R (c • x) (c • y)

lemma Compatible.sum (H : Compatible R) {ι : Type} [Fintype ι]
    {x : ι → X} {y : ι → Y} (he : ∀ i, R (x i) (y i)) (a : ι → ℝ) :
    R (∑ i, a i • x i) (∑ i, a i • y i) := by
  suffices ∀ s : Finset ι, R (∑ i ∈ s, a i • x i) (∑ i ∈ s, a i • y i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using H.zero
  | @insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi]; exact H.add (H.smul (he i) _) ih

lemma transfer (H : Compatible R) (e : Fin (k+1) → X) (hi : LinearIndependent ℝ e)
    (he : ∀ i, ∃ y, R (e i) y) {q : X → Prop} {p : Y → Prop}
    (hb : ∀ x ∈ Submodule.span ℝ (range e), q x)
    (ht : ∀ x y, R x y → q x → p y ∧ (y = 0 → x = 0)) :
    ∃ W : Submodule ℝ Y, k+1 ≤ Module.finrank ℝ W ∧ ∀ y ∈ W, p y := by
  choose f hf using he
  have hs (a : Fin (k+1) → ℝ) :=
    ht _ _ (H.sum hf a) (hb _ ((Submodule.mem_span_range_iff_exists_fun ℝ).mpr ⟨a,rfl⟩))
  have hli : LinearIndependent ℝ f :=
    Fintype.linearIndependent_iff.mpr fun a ha =>
      Fintype.linearIndependent_iff.mp hi _ ((hs a).2 ha)
  refine ⟨Submodule.span ℝ (range f),?_,fun y hy => ?_⟩
  · rw [finrank_span_eq_card hli,Fintype.card_fin]
  obtain ⟨a,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hy
  exact (hs a).1

lemma independent {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {J : X →L[ℝ] Z} {f : ℕ → X}
    (ho : Orthonormal ℝ (fun i => J (f i))) (k : ℕ) :
    LinearIndependent ℝ (fun i : Fin (k+1) => f i) := by
  have hi := ho.linearIndependent.comp (fun i : Fin (k+1) => i.val) Fin.val_injective
  exact LinearIndependent.of_comp J.toLinearMap hi
end Linear

end Corner.CompareLevel
