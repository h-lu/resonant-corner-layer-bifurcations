module
public import Resonant.BandTransfer.Result

@[expose] public noncomputable section
namespace Corner.AlmostFrame
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Away JetEnergy
variable {ι : Type} {R : Regime ι} {k n m : ℕ} {b : Bool} {c d : ι → ℝ}
    {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {x y u v : ι → Y} {w : ι → Fin k → Y}

lemma inner_cost (hx : Cost R b x) (hy : Cost R false y) :
    Cost R b (fun i => ⟪x i,y i⟫) :=
  Cost.of_le (Rate.prod hy hx (Eventually.of_forall fun _ => norm_nonneg _))
    (Eventually.of_forall fun _ => (norm_inner_le_norm ..).trans_eq (mul_comm ..))

lemma inner_close (hx : Approx R x y) (hu : Approx R u v) :
    Approx R (fun i => ⟪x i,u i⟫) (fun i => ⟪y i,v i⟫) := by
  refine ⟨inner_cost hx.right hu.right,
    ((inner_cost hx.diff hu.left).add (inner_cost hu.diff hx.right)).congr ?_⟩
  exact Eventually.of_forall fun i => by
    dsimp only
    rw [real_inner_comm (y i) (u i - v i),inner_sub_right,inner_sub_left]
    abel

lemma flat_smul (hc : Cost R b c) (hy : Cost R false y) :
    Cost R b (fun i => c i • y i) :=
  Cost.of_le (Rate.prod hy hc (Eventually.of_forall fun _ => norm_nonneg _))
    (Eventually.of_forall fun _ => ((norm_smul ..).trans (mul_comm ..)).le)

lemma sum_close {κ : Type} {Z : Type} [NormedAddCommGroup Z]
    {x y : ι → κ → Z} (s : Finset κ) (hx : ∀ a, Approx R (fun i => x i a) (fun i => y i a)) :
    Approx R (fun i => ∑ a ∈ s, x i a) (fun i => ∑ a ∈ s, y i a) := by
  refine ⟨Cluster.sum_cost s fun a => (hx a).right,?_⟩
  simp only [← Finset.sum_sub_distrib]
  exact Cluster.sum_cost _ fun a => (hx a).diff

lemma near_norm (hx : Approx R (fun i => ⟪x i,x i⟫) (fun _ => 1)) :
    Approx R (fun i => ‖x i‖) (fun _ => 1) := by
  refine ⟨Cost.const ..,Cost.of_le hx.diff (Eventually.of_forall fun i => ?_)⟩
  simp only [Real.norm_eq_abs,real_inner_self_eq_norm_sq]
  rw [show ‖x i‖ ^ 2 - 1 = (‖x i‖ - 1) * (‖x i‖ + 1) by ring, abs_mul]
  exact le_mul_of_one_le_right (abs_nonneg _) ((le_add_of_nonneg_left (norm_nonneg _)).trans
    (le_abs_self _))

lemma near_one (hx : Approx R c (fun _ => 1)) : ∀ᶠ i in R.l, 0 < c i := by
  filter_upwards [hx.diff 1,R.zero.eventually (gt_mem_nhds zero_lt_one)] with i hi hh
  simp only [Real.rpow_one,Real.norm_eq_abs] at hi
  linarith [(abs_le.mp hi).1]

lemma cost_unit (hx : Approx R (fun i => ⟪x i,x i⟫) (fun _ => 1)) : Cost R false x :=
  Cost.of_le (near_norm hx).left (Eventually.of_forall fun _ => by simp)
  
def normalize (x : Y) : Y := ‖x‖⁻¹ • x

lemma near_unit (hx : Approx R (fun i => ⟪x i,x i⟫) (fun _ => 1)) :
    Approx R (fun i => normalize (x i)) x := by
  have h := near_norm hx
  refine ⟨cost_unit hx,Cost.of_le h.diff ?_⟩
  filter_upwards [near_one h] with i hi
  dsimp only [normalize]
  rw [show ‖x i‖⁻¹ • x i - x i = (‖x i‖⁻¹ - (1:ℝ)) • x i by rw [sub_smul,one_smul],
    norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    show |‖x i‖⁻¹ - 1| * ‖x i‖ = |1 - ‖x i‖| by
      calc
        _ = |(‖x i‖⁻¹ - 1) * ‖x i‖| := by rw [abs_mul,abs_of_nonneg hi.le]
        _ = _ := by rw [sub_mul,inv_mul_cancel₀ hi.ne',one_mul],abs_sub_comm]
  
end Corner.AlmostFrame
