module
public import Resonant.Cluster.Gap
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
def alter (β : Weight B) (T : Frame B k) (D : MatrixR k) (μ : ℝ) : Op B :=
  μ • rest β T + T.comp ((D - ContinuousLinearMap.id ℝ _).comp (get β k T))

lemma alter_apply (β : Weight B) (T : Frame B k) (D : MatrixR k) (μ : ℝ) (v : X B) :
    alter β T D μ v = μ • rest β T v + T (D (get β k T v) - get β k T v) := rfl

def rhs (β : Weight B) (h : ℝ) : Op B :=
  (h^2)⁻¹ • ContinuousLinearMap.mul ℝ (X B) β.density

lemma rhs_apply (β : Weight B) (h : ℝ) (v : X B) :
    rhs β h v = (h^2)⁻¹ • (β.density * v) := rfl

def mult (β : Weight B) (h : ℝ) (u : X B) (T : Frame B k) (D : MatrixR k)
    (μ : ℝ) : Op B :=
  ContinuousLinearMap.mul ℝ (X B) (1-pot (h^3) u) + (rhs β h).comp (alter β T D μ)

/-- The selected block has been replaced by the identity, so collisions inside
it have no effect on invertibility. -/
def shift (β : Weight B) (h : ℝ) (u : X B) (T : Frame B k) (D : MatrixR k)
    (μ : ℝ) : Op B :=
  ContinuousLinearMap.id ℝ _ - (S B).comp (mult β h u T D μ)

lemma shift_apply (β : Weight B) (h : ℝ) (u : X B) (T : Frame B k) (D : MatrixR k)
    (μ : ℝ) (v : X B) : shift β h u T D μ v = v - S B (mult β h u T D μ v) := rfl

lemma shift_iff (hh : 0 < h) :
    shift β h u T D μ v = S B (rhs β h p) ↔
    Acts h u v (β.density*(p + alter β T D μ v)) := by
  rw [← weighted_forced β hh,← rhs_apply,shift_apply,sub_eq_iff_eq_add',← map_add,Forced]
  change v = S B ((1-pot (h^3) u)*v + rhs β h (alter β T D μ v) + rhs β h p) ↔ _
  rw [add_assoc,add_comm (rhs β h _),← map_add,eq_comm]

lemma alter_orth (hz : get β k T v = 0) (D : MatrixR k) (μ : ℝ) :
    alter β T D μ v = μ • v := by simp [alter_apply,rest_apply,hz]

namespace Gap
variable (G : Gap β h u T D μ a)
include G

lemma project (he : shift β h u T D μ v = S B (rhs β h p)) :
    get β k T v = get β k T p := by
  have hh := G.inv.project G.pos G.ortho ((shift_iff G.pos).mp he)
  rw [map_add,alter_apply,map_add,map_smul,G.ortho.rest_zero,smul_zero,zero_add,G.ortho,
    ← add_sub_assoc,sub_eq_iff_eq_add,add_comm (get β k T p),add_right_inj] at hh
  exact hh.symm

lemma invertible : (shift β h u T D μ).IsInvertible := by
  apply fredholm0 one_pos
  · convert ((S_compact B).comp_clm (mult β h u T D μ)).neg using 1
    funext w
    rw [shift_apply,one_smul,sub_right_comm,sub_self,zero_sub]
    rfl
  intro v hv
  have he : shift β h u T D μ v = S B (rhs β h 0) := by simp [hv]
  have hz := (G.project he).trans (map_zero _)
  have hh := (shift_iff G.pos).mp he
  rw [alter_orth hz] at hh
  have hb := G.bound _ _ hz hh
  rw [mul_zero,map_zero,norm_zero] at hb
  by_contra hn
  have hn' := β.mass_pos hn
  rw [β.mass_self] at hn'
  exact (mul_pos G.margin (lt_of_le_of_ne (norm_nonneg _)
    (fun h => by rw [← h] at hn'; norm_num at hn'))).not_ge hb
end Gap


end Corner.Cluster
