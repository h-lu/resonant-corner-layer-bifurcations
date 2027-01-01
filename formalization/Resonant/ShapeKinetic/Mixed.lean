module
public import Resonant.ShapeKinetic.Pure

@[expose] public noncomputable section
namespace Corner.ShapeKinetic
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}
open ShapeStrip ShapeOrder ShapeTaylor
open ShapeODE (Profile Sector Growing)
variable {B : Block v P} {u : graph S.A} {σ τ : Bool} {γ D : ℝ}
variable {U V W : Profile} {f g : Line} {κ : Bool} {m₀ : ℤ}
open ShapeSlide
open ShapeAngle (base)

lemma change02 (B : Block v P) (D₀ : ShapeSlide.Domain P.I K) :
    Rated K true 1 (change B 0 2) := by
  apply ((rated D₀ (xx_reg B.family) true).mul (r_tangent B.family D₀ true)).neg.eq
  intro q p
  simp [change,outer,normalRow,tangentRow,Strip.normal,Strip.tangent,val]

lemma change12 (B : Block v P) (D₀ : ShapeSlide.Domain P.I K) :
    Rated K true 1 (change B 1 2) := by
  apply ((rated D₀ (xx_reg B.family) true).mul (r_shift B.family D₀ true)).neg.eq
  intro q p
  simp [change,outer,normalRow,tangentRow,Strip.normal,Strip.tangent,val]

lemma paired (D₀ : ShapeSlide.Domain P.I K)
    (hk : K ⊆ interior B.K) (hs : S.L.potential = v.lower)
    (he : i = 2 ↔ j = 2)
    (ha : ShapeOrder.Pure K (GroundForm.parity i * GroundForm.parity j) (change B i j)) :
    Strong K i j (ShapeSpeed.matrix B S i j) :=
  (pure_slot B.family D₀.inside he ha).congr (model hk hs i j)

lemma separate (D₀ : ShapeSlide.Domain P.I K)
    (hk : K ⊆ interior B.K) (hs : S.L.potential = v.lower)
    (he : ¬ (i = 2 ↔ j = 2)) (ha : Rated K true 1 (change B i j)) :
    Strong K i j (ShapeSpeed.matrix B S i j) :=
  (mixed_slot B.family D₀.inside he ha).congr (model hk hs i j)

lemma swap (hh : Strong K i j (ShapeSpeed.matrix B S i j)) :
    Strong K j i (ShapeSpeed.matrix B S j i) := by
  rw [show ShapeSpeed.matrix B S j i = ShapeSpeed.matrix B S i j from
    funext fun _ => corrected_symm _ _ _ _ _]
  exact hh.swap

theorem slots (D₀ : ShapeSlide.Domain P.I K)
    (hk : K ⊆ interior B.K) (hs : S.L.potential = v.lower)
    (hv : ShapeOrder.Pure K 1 (potential B)) : Slots B S K := by
  have h₀₀ := paired (i := 0) (j := 0) D₀ hk hs (by decide) (by
    simpa [GroundForm.parity] using change00 B.family D₀ hv)
  have h₀₁ := paired (i := 0) (j := 1) D₀ hk hs (by decide) (by
    simpa [GroundForm.parity] using change01 B.family D₀ B)
  have h₁₁ := paired (i := 1) (j := 1) D₀ hk hs (by decide) (by
    simpa [GroundForm.parity] using change11 B.family D₀ B)
  have h₂₂ := paired (i := 2) (j := 2) D₀ hk hs (by decide) (by
    simpa [GroundForm.parity] using change22 B.family D₀ B)
  have h₀₂ := separate (i := 0) (j := 2) D₀ hk hs (by decide) (change02 B D₀)
  have h₁₂ := separate (i := 1) (j := 2) D₀ hk hs (by decide) (change12 B D₀)
  intro i j
  fin_cases i <;> fin_cases j
  · exact h₀₀
  · exact h₀₁
  · exact h₀₂
  · exact swap h₀₁
  · exact h₁₁
  · exact h₁₂
  · exact swap h₀₂
  · exact swap h₁₂
  · exact h₂₂

end Corner.ShapeKinetic
