module
public import Resonant.ShapeKinetic.Change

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

variable (hf : TorusFamily P) (D₀ : ShapeSlide.Domain P.I K)
include hf D₀

lemma r_normal : Rated K false 1 (normalRate P) :=
  (rated_step K false).mul (rated D₀ (logZ_reg hf) false)

lemma r_tangent (κ : Bool) : Rated K κ 1 (tangentRate P) :=
  (rated_step K κ).mul (rated D₀ (logX_reg hf) κ)

lemma r_shift (κ : Bool) : Rated K κ 1 (shift P) :=
  ((rated_step K κ).mul (rated_normal K κ)).mul (rated D₀ (twist_reg hf) κ)

lemma norm_cross : ShapeOrder.Pure K (-1) (slide (zz P) * normalRate P) := by
  have he : ShapeOrder.Pure K (-1) step := ShapeOrder.Pure.exact_odd (rated_step K false)
    (Eventually.of_forall fun y => Eventually.of_forall fun q => by simp [step])
  apply (ShapeSlide.mul D₀ (ShapeMetric.product (zz_reg hf) (logZ_reg hf)) _ he).eq
  intro q p
  simp only [normalRate,Pi.mul_apply,slide]
  ring

lemma change01 (B : Block v P) : ShapeOrder.Pure K (-1) (change B 0 1) := by
  have h₁ := (norm_cross hf D₀).neg
  have h₂ := ShapeOrder.Pure.high
    (((rated D₀ (xx_reg hf) false).mul (r_tangent hf D₀ false)).mul (r_shift hf D₀ false)) (-1)
  apply (h₁.add h₂).eq
  intro q p
  simp [change,outer,normalRow,tangentRow,Strip.normal,Strip.tangent,val]

lemma change11 (B : Block v P) : ShapeOrder.Pure K 1 (change B 1 1) := by
  have h₁ := cancellation D₀ (difference (zz_reg hf) (one_reg _)) (zz_zero hf)
  have h₂ := ShapeOrder.Pure.high
    ((rated D₀ (xx_reg hf) false).mul ((r_shift hf D₀ false).power 2)) 1
  apply (h₁.add h₂).eq
  intro q p
  simp [change,outer,normalRow,tangentRow,Strip.normal,Strip.tangent,val,slide]
  ring

lemma change22 (B : Block v P) : ShapeOrder.Pure K 1 (change B 2 2) := by
  apply (cancellation D₀ (difference (xx_reg hf) (square (rho_reg _))) (xx_zero hf)).eq
  intro q p
  simp [change,outer,normalRow,tangentRow,Strip.normal,Strip.tangent,val,slide,rho]

lemma change00 (hv : ShapeOrder.Pure K 1 (potential B)) :
    ShapeOrder.Pure K 1 (change B 0 0) := by
  have h₁ := ShapeOrder.Pure.high
    ((rated D₀ (zz_reg hf) false).mul ((r_normal hf D₀).power 2)) 1
  have h₂ := ShapeOrder.Pure.high
    ((rated D₀ (xx_reg hf) false).mul ((r_tangent hf D₀ false).power 2)) 1
  apply ((h₁.add h₂).add hv).eq
  intro q p
  simp [change,outer,normalRow,tangentRow,Strip.normal,Strip.tangent,val]
  ring

end Corner.ShapeKinetic
