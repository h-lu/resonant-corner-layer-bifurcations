module
public import Resonant.MeanSpec.Multipliers

@[expose] public noncomputable section
namespace Corner.MeanSpec
open Set Filter Topology Metric MeasureTheory TopologicalSpace Physical Outside
open Nonlinear Folds Reduce Away Locality MeanZoom
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 440000
variable {N : ℕ} {d : Data N} {B : Base N} {x y z : E N}
  {D Ω T : Set (E N)} {S : Set (Field N)} {U V : Family N}
  {v : Normal} {u w f g φ ψ p q : Field N} {i j k n : ℕ} {a b c h r s t L K : ℝ}
  {ι : Type} {R : Regime ι} {α β : ι → ℝ} {Y W F G P Q : ι → Field N}
  {Λ : Refs N} {A : Corner.Jets N} {δ : Line} {I : ι → ℕ}

structure Bridge (R : Regime ι) (v : Normal) (B : Base N) (S : Set (Field N)) (D : Set (E N))
    (Λ : Refs N) (a : ℝ) (δ : Line) (P Q F G : ι → Field N) : Prop where
  left : Trial R v B S D Λ a δ P F
  right : Trial R v B S D Λ a δ Q G
  common : ∀ᶠ i in R.l, JetEq D (Lap (P i)) (Lap (Q i))

variable (H : Bridge R v B S D Λ a δ P Q F G)
include H

lemma Bridge.symm : Bridge R v B S D Λ a δ Q P G F :=
  ⟨H.right,H.left,H.common.mono fun _ hi _ hx n => (hi _ hx n).symm⟩

lemma Bridge.across {κ : Type} (T : ι → Set κ) :
    Bridge (RankOne.across R T) v B S D Λ a δ (P ∘ Prod.fst) (Q ∘ Prod.fst)
      (F ∘ Prod.fst) (G ∘ Prod.fst) :=
  ⟨H.left.across T,H.right.across T,(RankOne.range_fst R T).eventually H.common⟩


end Corner.MeanSpec
