module
public import Resonant.Cluster.OperatorCost
@[expose] public noncomputable section
namespace Corner.Cluster
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Nonlinear Folds Reduce
variable {N k n m : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u v w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k}
variable {β : Weight B}
variable {A : Spectrum β U h} {T : Frame B k} {D : MatrixR k}
open Away Isolate
variable {ι : Type} {R : Regime ι} {H Λ δ : ι → ℝ}
    {V W Q : ι → X B} {F : ι → Frame B k} {M : ι → MatrixR k} {flat : Bool}
variable {K : ι → Correction B k} {l : ι → Levels k}
lemma affine_cost (hk : Cost R false K) : Cost R false (fun i => affine (K i)) := by
  apply RankOne.operator_cost
  intro w hw
  apply RankOne.operator_cost
  intro x hx
  have hh := bil_cost (E₁ := X B) (E₂ := Frame B k) (E₃ := Frame B k)
    (product B k) hw (cost_fst hx)
  have h₁ := apply_right hk ((Cost.const R (0 : MatrixR k)).prod hh)
  exact h₁

lemma linear_cost (hk : Cost R false K) (hf : Cost R false F) :
    Cost R false (fun i => linear (K i) (F i)) := by
  apply RankOne.operator_cost
  intro w hw
  have hh := bil_cost (E₁ := X B) (E₂ := Frame B k) (E₃ := Frame B k)
    (product B k) hw hf
  have h₁ := apply_right hk ((Cost.const R (0 : MatrixR k)).prod hh)
  exact h₁

lemma quadratic_cost (β : Weight B) (hk : Cost R false K) :
    Cost R false (fun i => quadratic β (K i)) := by
  apply RankOne.operator_cost
  intro x hx
  apply RankOne.operator_cost
  intro y hy
  have h₁ := comp_cost (get_cost β (cost_fst hx)) (cost_fst hy)
  have h₂ := comp_cost (cost_fst hx) (cost_snd hy)
  have h₃ := apply_right hk ((h₁.smul (Cost.const R (-(1/2:ℝ)))).prod
    (Cost.const R (0 : Frame B k)))
  have h₄ := apply_right hk ((Cost.const R (0 : MatrixR k)).prod h₂)
  exact h₃.sub h₄


end Corner.Cluster
