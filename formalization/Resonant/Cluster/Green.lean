module
public import Resonant.Cluster.Shift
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
def green (β : Weight B) (h : ℝ) (u : X B) (T : Frame B k) (D : MatrixR k)
    (μ : ℝ) : Op B :=
  (shift β h u T D μ).inverse.comp ((S B).comp ((rhs β h).comp (rest β T)))

namespace Gap
variable (G : Gap β h u T D μ a)
include G

lemma shift_green (p : X B) :
    shift β h u T D μ (green β h u T D μ p) = S B (rhs β h (rest β T p)) :=
  (G.invertible.inverse_apply_eq.mp rfl).symm

lemma orth (p : X B) : get β k T (green β h u T D μ p) = 0 :=
  (G.project (G.shift_green p)).trans (G.ortho.rest_zero p)

lemma solves (p : X B) :
    Acts h u (green β h u T D μ p) (β.density*(rest β T p + μ • green β h u T D μ p)) := by
  have hh := (shift_iff G.pos).mp (G.shift_green p)
  rwa [alter_orth (G.orth p)] at hh

lemma unique (hz : get β k T v = 0) (he : Acts h u v (β.density*(rest β T p + μ • v))) :
    v = green β h u T D μ p := by
  apply G.invertible.injective
  rw [G.shift_green,shift_iff G.pos,alter_orth hz]
  exact he

lemma estimate (p : X B) :
    ‖emb B (β.inv * green β h u T D μ p)‖ ≤ a⁻¹ * ‖emb B (β.inv*p)‖ := by
  rw [le_inv_mul_iff₀ G.margin]
  exact (G.bound _ _ (G.orth p) (G.solves p)).trans (G.ortho.contract p)

lemma shift_block (ξ : E k) :
    shift β h u T D μ (T ξ) = S B (rhs β h (T ξ)) := by
  rw [shift_iff G.pos,alter_apply,rest_apply,G.ortho,sub_self,smul_zero,zero_add,
    map_sub,add_sub_cancel]
  exact G.inv ξ

lemma full (p : X B) : (shift β h u T D μ).inverse (S B (rhs β h p)) =
    green β h u T D μ p + T (get β k T p) := by
  rw [G.invertible.inverse_apply_eq,map_add,G.shift_block,G.shift_green,
    ← map_add,← map_add,rest_apply,sub_add_cancel]

def input (β : Weight B) (h : ℝ) (q : X B) := h^2 • (β.square*q)

lemma inverse (p : X B) :
    let f := input β h (mult β h u T D μ p)
    (shift β h u T D μ).inverse p = p + (green β h u T D μ f + T (get β k T f)) := by
  dsimp only
  rw [← G.full,G.invertible.inverse_apply_eq,map_add,
    show shift β h u T D μ ((shift β h u T D μ).inverse _) = _ from
      (G.invertible.inverse_apply_eq.mp rfl).symm,shift_apply,rhs_apply,input,
    mul_smul_comm,β.cancel',inv_smul_smul₀ (sq_pos_of_pos G.pos).ne',sub_add_cancel]
end Gap


end Corner.Cluster
