module
public import Resonant.Cluster.Interval
public import Resonant.Reduce.Signs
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
def Narrow (β : Weight B) (a : ℝ) (w : X B) :=
  ‖(2:ℝ) • (β.square*w)‖ ≤ a/2

lemma Narrow.emb (hw : Narrow β a w) (v : X B) :
    ‖includeX β (β.square * twice w v)‖ ≤ a/2 * ‖includeX β v‖ := by
  rw [twice_apply,mul_smul_comm,← mul_assoc,← smul_mul_assoc]
  exact (include_mul ..).trans (mul_le_mul_of_nonneg_right hw (norm_nonneg _))

lemma Narrow.form (hw : Narrow β a w) (v : X B) :
    |pair B (twice w v) v| ≤ a/2 * β.mass v v := by
  rw [← β.mass_sq,← include_norm,sq,← mul_assoc]
  exact (abs_real_inner_le_norm (includeX β (β.square * twice w v)) (includeX β v)).trans
    (mul_le_mul_of_nonneg_right (hw.emb v) (norm_nonneg _))

lemma Gap.injective_off (G : Gap β h u T D 0 a) (hw : Narrow β a w)
    (he : Acts h (u + h • w) v 0) (hz : get β k T v = 0) : v = 0 := by
  have hq := G.bound v (-(β.square * twice w v)) hz (by
    rw [zero_smul,add_zero,mul_neg,β.cancel',twice_apply,← zero_sub]
    exact he.unshift)
  change a * ‖includeX β v‖ ≤ ‖includeX β (-(β.square * twice w v))‖ at hq
  rw [map_neg,norm_neg] at hq
  by_contra hn
  exact (mul_lt_mul_of_pos_right (half_lt_self G.margin) (include_pos β hn)).not_ge
    (hq.trans (hw.emb v))

lemma Spans.separated (H : Spans A I T) (Lw : Band A (Iio 0 \ I) m) (y : E m) :
    get β k T (Lw.put y) = 0 := by
  apply ext_inner_left ℝ
  intro ξ
  rw [inner_zero_right,← adjoint,Lw.put_apply,map_sum]
  exact Finset.sum_eq_zero fun j _ => by
    rw [map_smul,β.comm]
    change y j • A.coeff (Lw.ix j) (T ξ) = 0
    rw [H.outside _ (Lw.mem j).2,smul_zero]

def Exterior (A : Spectrum β U h) (I : Set ℝ) (a : ℝ) :=
  ∀ i, A.val i ∉ I → a ≤ |A.val i|

lemma Exterior.lower (H : Exterior A I a) (hs : Spans A I T)
    (he : Acts h A.base v p) (hz : get β k T v = 0) (hl : get β m Lw.put v = 0) :
    a * β.mass v v ≤ pair B p v := by
  rw [← β.mass_sq]
  refine hasSum_le ?_ ((A.parseval v v).mul_left a) (A.parseval (β.square*p) v)
  intro i
  rw [A.weighted (show Acts h A.base v (β.density*(β.square*p)) by simpa using he),
    mul_assoc]
  by_cases hi : A.val i ∈ I
  · rw [hs.zero hi hz]; simp
  by_cases h₁ : A.val i < 0
  · rw [Lw.spans.zero ⟨h₁,hi⟩ hl]; simp
  have hg := H i hi
  rw [abs_of_nonneg (le_of_not_gt h₁)] at hg
  exact mul_le_mul_of_nonneg_right hg (mul_self_nonneg _)


end Corner.Cluster
