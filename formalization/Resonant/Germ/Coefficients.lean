module
public import Resonant.Germ.Radius
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

@[expose] public noncomputable section
namespace Corner.Germ
open Set Filter Topology Metric
open scoped Classical NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


abbrev Series := BoundedContinuousFunction ℕ ℝ

variable {p : FormalMultilinearSeries ℝ E ℝ} {r C : ℝ} {v : E}
namespace Bound
variable (b : Bound p r C) (hv : ‖v‖ ≤ 1)

def value (p : FormalMultilinearSeries ℝ E ℝ) (r : ℝ) (v : E) (l : ℕ) (a : Fin l → E) (k : ℕ) :=
  r^k * (p.changeOriginSeries k l a fun _ => v)

include b hv in
lemma value_le (l : ℕ) (a : Fin l → E) (k : ℕ) :
    ‖value p r v l a k‖ ≤ C / r^l * ∏ i, ‖a i‖ := by
  have hr := b.pos
  have ht := (p.changeOriginSeries k l a).le_opNorm (fun _ => v)
  rw [Fin.prod_const] at ht
  have h := ht.trans (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hv))
  rw [value,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ r^k)]
  exact (mul_le_mul_of_nonneg_left (h.trans ((p.changeOriginSeries k l).le_opNorm a))
    (by positivity : 0 ≤ r^k)).trans (by
    rw [← mul_assoc,mul_comm (r^k)]
    exact mul_le_mul_of_nonneg_right (b.bound k l)
      (Finset.prod_nonneg (fun _ _ => norm_nonneg _)))

def terms (b : Bound p r C) (hv : ‖v‖ ≤ 1) (l : ℕ) :
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin l => E) Series where
  toFun a := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (value p r v l a) _ (b.value_le hv l a)
  map_update_add' := by
    intro _ a i x y
    ext k
    change value p r v l _ k = value p r v l _ k + value p r v l _ k
    rw [value,value,value,ContinuousMultilinearMap.map_update_add,
      add_apply,mul_add]
  map_update_smul' := by
    intro _ a i c x
    ext k
    change value p r v l _ k = c • value p r v l _ k
    rw [value,value,ContinuousMultilinearMap.map_update_smul,
      smul_apply,smul_eq_mul,smul_eq_mul,mul_left_comm]

include b hv in
lemma terms_le (l : ℕ) (a : Fin l → E) :
    ‖b.terms hv l a‖ ≤ C / r^l * ∏ i, ‖a i‖ := by
  have := b.pos
  have := b.nonneg
  exact (BoundedContinuousFunction.norm_le (by positivity)).mpr (b.value_le hv l a)

def seq (b : Bound p r C) (hv : ‖v‖ ≤ 1) : FormalMultilinearSeries ℝ E Series :=
  fun l => (b.terms hv l).mkContinuous (C / r^l) (b.terms_le hv l)

lemma seq_radius (b : Bound p r C) (hv : ‖v‖ ≤ 1) :
    ENNReal.ofReal r ≤ (b.seq hv).radius := by
  have hr := b.pos
  have hc := b.nonneg
  rw [ENNReal.ofReal]
  apply FormalMultilinearSeries.le_radius_of_bound _ C
  intro l
  rw [Real.coe_toNNReal _ hr.le]
  exact (le_div_iff₀ (pow_pos hr _)).mp
    ((b.terms hv l).mkContinuous_norm_le (by positivity) (b.terms_le hv l))
end Bound

end Corner.Germ
