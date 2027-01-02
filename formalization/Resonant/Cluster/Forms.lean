module
public import Resonant.Cluster.Signs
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
variable {Lw : Band A (Iio 0 \ I) m} {C : Resolution B h g}
    {Z : Frame B k} {M : MatrixR k}
lemma Exterior.above (H : Exterior A I a) (ha : 0 < a) (hs : Spans A I T)
    (hw : Narrow β a w) (he : Acts h (A.base+h • w) v p)
    (hz : get β k T v = 0) (hl : get β m Lw.put v = 0) : 0 ≤ pair B p v := by
  have ht := H.lower hs he.unshift hz hl
  rw [map_sub,sub_apply,← twice_apply] at ht
  have hh : 0 ≤ β.mass v v := by rw [β.mass_self]; exact sq_nonneg _
  linarith [(abs_le.mp (hw.form v)).1,mul_nonneg ha.le hh]

def Band.force (M : Band A I m) (y : E m) := β.density * M.put (M.block y)

lemma Exterior.negative (H : Exterior A I a) (Lw : Band A (Iio 0 \ I) m) (y : E m) :
    pair B (Lw.force y) (Lw.put y) ≤ -a*‖y‖^2 := by
  rw [Band.force,← β.mass_left,Lw.ortho.inner,← real_inner_self_eq_norm_sq,dotE,dotE y y,
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hi := H _ (Lw.mem i).2
  rw [abs_of_neg (Lw.mem i).1] at hi
  rw [Lw.block_apply,mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (mul_self_nonneg _)

lemma Exterior.below (H : Exterior A I a) (ha : 0 < a) (hw : Narrow β a w)
    (Lw : Band A (Iio 0 \ I) m) {y : E m} (hy : y ≠ 0) :
    pair B (Lw.force y + twice w (Lw.put y)) (Lw.put y) < 0 := by
  have h₁ := (abs_le.mp (hw.form (Lw.put y))).2
  rw [Lw.ortho.norm] at h₁
  rw [map_add,add_apply]
  linarith only [h₁,H.negative Lw y,mul_pos ha (sq_pos_of_pos (norm_pos_iff.mpr hy))]

/-- The actual tangent to a lifted graph is normalized by the square root
of the time-dependent scalar weight. -/
structure Tangent (β : Weight B) (h : ℝ) (u : X B) (T Z : Frame B k) (M : MatrixR k) :
    Prop where
  pos : 0 < h
  left : ∀ ξ, get β k T (Z ξ) = ξ
  acts : ∀ ξ, Acts h u (Z ξ) (β.density * T (M ξ))

lemma Tangent.symmetric (H : Tangent β h u T Z M) : LinearMap.IsSymmetric M.toLinearMap := by
  intro ξ η
  have he := (H.acts ξ).symm (H.acts η) H.pos
  rw [← β.mass_left,mass_right,β.comm (Z ξ),adjoint,adjoint,H.left,H.left,
    real_inner_comm ξ (M η)] at he
  exact he

lemma Tangent.sum_form (H : Tangent β h u T Z M) (he : Acts h u v p)
    (hz : get β k T v = 0) (ξ : E k) :
    pair B (p + β.density * T (M ξ)) (v + Z ξ) = pair B p v + ⟪M ξ,ξ⟫ := by
  have hx := he.symm (H.acts ξ) H.pos
  rw [mass_right,β.comm,adjoint,hz,inner_zero_right] at hx
  rw [map_add (pair B),add_apply,map_add,hx,add_zero,← β.mass_left,adjoint,
    map_add,hz,zero_add,H.left]

lemma Tangent.kernel_proj (H : Tangent β h u T Z M) (he : Acts h u v 0) :
    M (get β k T v) = 0 := by
  have hz := (H.acts (M (get β k T v))).symm he H.pos
  rw [← β.mass_left,adjoint,map_zero] at hz
  have hh : ⟪M (M (get β k T v)),get β k T v⟫ =
      ⟪M (get β k T v),M (get β k T v)⟫ := H.symmetric _ _
  exact inner_self_eq_zero.mp (hh.symm.trans hz)


end Corner.Cluster
