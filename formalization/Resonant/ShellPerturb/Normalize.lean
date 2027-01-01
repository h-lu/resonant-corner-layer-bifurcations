module
public import Resonant.ShellPerturb.Block

@[expose] public noncomputable section
namespace Corner.ShellPerturb
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
open Physical Nonlinear Folds Reduce Locality
variable {N i j k l n m : ℕ} {d e : Data N} {B B' : Base N} {v : Normal}
  {a b c r s t ε δ μ h C M : ℝ} {φ ψ u w p q z : Field N} {F G R U : Family N}
  {x y : E N} {J : Finset ℕ}

variable {A : Resolution B h u} {y₀ z₀ w₀ : X B}


lemma as_mode (ha : Acts h A.base y₀ (μ • y₀)) (he : ‖emb B y₀‖ = 1) :
    ∃ φ, Mode B.d h u μ φ ∧ Realizes B φ y₀ := by
  obtain ⟨w,hw,hv⟩ := ha.first A.pos
  have hr : Realizes B w y₀ := hv
  obtain ⟨φ,hφ,hc,hp⟩ := ha.classical A.pos A.reg A.base_eq
    (g := μ • w) (fun x _ => (contDiffAt_const.smul hw.contDiffAt)) (hr.smul _)
  refine ⟨φ,⟨hφ,?_,fun x hx => ?_⟩,hc⟩
  · rw [← pair_rep hc hc,pair_self,he,one_pow]
  have hh := hp ⟨x,subset_closure hx⟩
  rw [ContinuousMap.smul_apply,← hc] at hh
  exact hh

lemma renorm (ha : Acts h A.base y₀ (μ • y₀)) (he : ‖emb B y₀‖ = a) (hp : 0 < a) :
    ∃ φ, Mode B.d h u μ φ ∧ Realizes B φ (a⁻¹ • y₀) := by
  have hs := ha.smul a⁻¹
  rw [smul_comm a⁻¹ μ] at hs
  exact as_mode hs (by rw [map_smul,norm_smul,Real.norm_of_nonneg (by positivity),he,inv_mul_cancel₀ hp.ne'])

lemma near_unit (he : ‖emb B y₀‖ = 1) (ha : ‖emb B w₀‖ = a)
    (hr : ‖emb B (y₀-w₀)‖ ≤ ε) :
    |1-a| ≤ ε := by
  rw [map_sub] at hr
  rw [← he,← ha]
  exact (abs_norm_sub_norm_le ..).trans hr

lemma near_normalized (he : ‖emb B y₀‖ = 1) (ha : ‖emb B w₀‖ = a)
    (hr : ‖emb B (y₀-w₀)‖ ≤ ε) (hp : 0 < a) :
    ‖emb B (y₀-a⁻¹ • w₀)‖ ≤ 2*ε := by
  rw [map_sub]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (emb B w₀) _).trans ?_
  rw [map_sub] at hr
  rw [two_mul]
  refine add_le_add hr ?_
  rw [map_smul,← one_smul ℝ (emb B w₀),smul_smul,mul_one,← sub_smul,norm_smul,
    Real.norm_eq_abs,ha,← show |(1-a⁻¹)*a| = |1-a⁻¹| * a by rw [abs_mul,abs_of_pos hp],
    sub_mul,one_mul,inv_mul_cancel₀ hp.ne',abs_sub_comm]
  exact near_unit he ha (by rwa [map_sub])


end Corner.ShellPerturb
