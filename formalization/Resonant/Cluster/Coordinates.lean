module
public import Resonant.Cluster.Center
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
lemma Spans.compare {T' : Frame B n} (ht : Spans A I T) (ht' : Spans A I T') :
    k ≤ n := by
  let L := (get β n T').toLinearMap.comp T.toLinearMap
  have hi : Function.Injective L := by
    have hl : Function.LeftInverse ((get β k T).comp T') L := by
      intro ξ
      change get β k T (T' (get β n T' (T ξ))) = ξ
      rw [ht'.complete (fun i hi => ht.outside i hi _),ht.ortho]
    exact hl.injective
  simpa only [finrank_euclideanSpace_fin] using LinearMap.finrank_le_finrank_of_injective hi

lemma Spans.count (he : Spans A I T) (hu : BddAbove I) (hc : 0 < c h) :
    WCount B.d U β.field c h I k := by
  obtain ⟨M⟩ := band A hu
  have hd := le_antisymm (he.compare M.spans) (M.spans.compare he)
  rw [hd]
  exact M.count hc

lemma block_bound (ha : 0 ≤ a) (he : ∀ ξ : E k, ∀ i, |D ξ i| ≤ a * |ξ i|) :
    ‖D‖ ≤ a := by
  refine D.opNorm_le_bound ha fun ξ => ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Real.norm_eq_abs,Real.norm_eq_abs,← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (he ξ j) _

lemma Band.block_bound (M : Band A I k) (ha : 0 ≤ a) (hi : ∀ μ ∈ I, |μ| ≤ a) :
    ‖M.block‖ ≤ a := by
  apply Cluster.block_bound ha
  intro ξ i
  rw [M.block_apply,abs_mul]
  exact mul_le_mul_of_nonneg_right (hi _ (M.mem i)) (abs_nonneg _)

lemma Invariant.outside (hi : Invariant β h A.base T D) (ho : Ortho β T)
    {i : ℕ} (hg : ‖D‖ < |A.val i|) (ξ : E k) : A.coeff i (T ξ) = 0 := by
  have hx := A.acts i
  rw [← mul_smul_comm] at hx
  have he := hi.project A.setup.pos ho hx
  rw [map_smul] at he
  have hn : get β k T (A.vec i) = 0 := by
    by_contra hn
    have ht := D.le_opNorm (get β k T (A.vec i))
    rw [← he,norm_smul,Real.norm_eq_abs] at ht
    exact (mul_lt_mul_of_pos_right hg (norm_pos_iff.mpr hn)).not_ge ht
  rw [Spectrum.coeff,β.comm,adjoint,hn,inner_zero_right]

lemma Invariant.remainder (hi : Invariant β h u T D) (hh : 0 < h) (ho : Ortho β T)
    (he : Acts h u v (β.density*p)) :
    Acts h u (rest β T v) (β.density*rest β T p) := by
  rw [rest_apply,rest_apply,mul_sub,hi.project hh ho he]
  exact he.sub (hi _)


end Corner.Cluster
