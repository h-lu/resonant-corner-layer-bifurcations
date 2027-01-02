module
public import Resonant.Cluster.Coordinates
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
def includeX (β : Weight B) := (emb B).comp β.applyInv

lemma include_norm (β : Weight B) (w : X B) :
    ‖includeX β w‖^2 = β.mass w w := (β.mass_self w).symm

lemma include_pos (β : Weight B) (hv : v ≠ 0) : 0 < ‖includeX β v‖ := by
  have hh := β.mass_pos hv
  rw [← include_norm] at hh
  exact lt_of_le_of_ne (norm_nonneg _) fun he => by rw [← he] at hh; norm_num at hh

lemma mass_bound (β : Weight B) (v w : X B) :
    β.mass v w ≤ ‖includeX β v‖ * ‖includeX β w‖ :=
  real_inner_le_norm (includeX β v) (includeX β w)

lemma include_mul (β : Weight B) (v w : X B) :
    ‖includeX β (v*w)‖ ≤ ‖v‖ * ‖includeX β w‖ := by
  change ‖emb B (β.inv*(v*w))‖ ≤ _
  rw [mul_left_comm]
  exact emb_mul _ _

lemma include_frame (ho : Ortho β T) (ξ : E k) :
    ‖includeX β (T ξ)‖ = ‖ξ‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ((include_norm ..).trans (ho.norm _))

lemma extraction_norm (β : Weight B) (T : Frame B k) (v : X B) :
    ‖get β k T v‖ ≤ ‖includeX β‖ * ‖T‖ * ‖includeX β v‖ := by
  let ξ := get β k T v
  by_cases hξ : ξ = 0
  · change ‖ξ‖ ≤ _
    rw [hξ,norm_zero]; positivity
  have he := mass_bound β (T ξ) v
  rw [adjoint,show get β k T v = ξ from rfl,real_inner_self_eq_norm_sq,sq] at he
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hξ)
  refine he.trans ?_
  rw [← mul_assoc,mul_comm ‖ξ‖,mul_assoc ‖includeX β‖]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact ((includeX β).le_opNorm _).trans (mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _))

lemma Gap.control (G : Gap β h u T D 0 a) {T' : Frame B k}
    (hd : ‖includeX β‖ * ‖T-T'‖ ≤ 1/8) (hz : get β k T' v = 0)
    (he : Acts h u v (β.density*p)) :
    a * (7/8 * ‖includeX β v‖) ≤ ‖includeX β p‖ := by
  have hv := extraction_norm β (T-T') v
  rw [map_sub,sub_apply,hz,sub_zero,← include_frame G.ortho] at hv
  have hb := G.bound _ (rest β T p) (G.ortho.rest_zero v)
    (by rw [zero_smul,add_zero]; exact G.inv.remainder G.pos G.ortho he)
  refine le_trans (mul_le_mul_of_nonneg_left ?_ G.margin.le) (hb.trans (G.ortho.contract p))
  change 7/8 * ‖includeX β v‖ ≤ ‖includeX β (rest β T v)‖
  rw [rest_apply,map_sub]
  have ht := hv.trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
  linarith only [ht,norm_sub_norm_le (includeX β v) (includeX β (T (get β k T v)))]


end Corner.Cluster
