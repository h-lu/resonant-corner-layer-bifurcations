module
public import Resonant.Cluster.Real
public import Resonant.RankOne.Bounds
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
lemma Invariant.project (he : Invariant β h u T D) (hh : 0 < h) (ho : Ortho β T)
    (hv : Acts h u v (β.density*p)) : get β k T p = D (get β k T v) := by
  apply ext_inner_left ℝ
  intro ξ
  have h₁ := (he ξ).symm hv hh
  rw [← β.mass_left,mass_right,adjoint,adjoint] at h₁
  exact h₁.symm.trans (he.symmetric hh ho ξ (get β k T v))

/-- Separation is only required on the orthogonal complement.
The loss is measured in units of the physical weighted operator. -/
structure Gap (β : Weight B) (h : ℝ) (u : X B) (T : Frame B k) (D : MatrixR k)
    (μ a : ℝ) : Prop where
  pos : 0 < h
  margin : 0 < a
  ortho : Ortho β T
  inv : Invariant β h u T D
  bound : ∀ v p, get β k T v = 0 → Acts h u v (β.density*(p + μ • v)) →
    a * ‖emb B (β.inv*v)‖ ≤ ‖emb B (β.inv*p)‖

lemma Spans.gap (H : Spans A I T) (he : Invariant β h A.base T D)
    (ha : 0 < a) (hg : ∀ i, A.val i ∉ I → a ≤ |A.val i - μ|) :
    Gap β h A.base T D μ a := by
  refine ⟨A.setup.pos,ha,H.ortho,he,fun v p hv hp => ?_⟩
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow]
  refine hasSum_le (fun i => ?_) ((A.sum_sq _).mul_left (a^2)) (A.sum_sq _)
  by_cases hi : A.val i ∈ I
  · rw [H.zero hi hv,zero_pow (by decide : 2 ≠ 0),mul_zero]
    exact sq_nonneg _
  have hl := A.weighted hp i
  rw [map_add,map_smul,smul_eq_mul,← eq_sub_iff_add_eq,← sub_mul] at hl
  rw [hl,mul_pow]
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ ha.le (hg _ hi) 2).trans_eq
    (sq_abs _)) (sq_nonneg _)

lemma Ortho.contract (ho : Ortho β T) (v : X B) :
    ‖emb B (β.inv * rest β T v)‖ ≤ ‖emb B (β.inv*v)‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← β.mass_self,← β.mass_self,rest_apply]
  simp only [map_sub,sub_apply,β.comm v (T _),ho.norm,adjoint β T _ v,real_inner_self_eq_norm_sq]
  linarith [sq_nonneg ‖get β k T v‖]

lemma weighted_forced (β : Weight B) (hh : 0 < h) :
    Forced (pot (h^3) u) v ((h^2)⁻¹ • (β.density*p)) ↔ Acts h u v (β.density*p) := by
  rw [acts_iff hh,smul_inv_smul₀ (sq_pos_of_pos hh).ne']

lemma forced_shift (β : Weight B) (hh : 0 < h) :
    Forced (pot (h^3) u - ((h^2)⁻¹ * μ) • β.density) v ((h^2)⁻¹ • (β.density*p)) ↔
      Acts h u v (β.density * (p + μ • v)) := by
  rw [← weighted_forced β hh,Forced,Forced]
  rw [sub_sub_eq_add_sub,add_sub_right_comm,add_mul,smul_mul_assoc,
    mul_add,mul_smul_comm,smul_add,smul_smul,add_right_comm,add_assoc]


end Corner.Cluster
