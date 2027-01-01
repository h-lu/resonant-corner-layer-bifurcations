module
public import Resonant.Reference.Wall

@[expose] public noncomputable section
namespace Corner.LogBounds
open Set Filter Topology Metric
open scoped Classical NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff RealInnerProductSpace
open RefBuild NormalODE Outside Physical
variable {N : ℕ} {d : Data N} {x y z n : E N} {K O D : Set (E N)}
    {v : Normal} {U : Family N} {Y : E N → Line}
    {χ : Line} {h r s b : ℝ}


/-- The nearest wall ray from a point of the closed domain always points inward.
The collar in the composite estimate can have a different radius from the smooth collar. -/
lemma depth_eq (hd : Geometry d) (hx : x ∈ d.closed) : depth d x = bdryDist d x := by
  obtain ⟨a,hw⟩ := wall_exists hd
  by_cases hi : x ∈ d.Ω
  · obtain ⟨he,ha⟩ := foot_ray hd x
    have hz := (foot_info hd x).1
    suffices 0 ≤ depth d x from (abs_of_nonneg this).symm.trans ha
    by_contra! hh
    have hs : d.Ω ≠ univ := fun h => by simp [h] at hz
    obtain ⟨w,hf,hg⟩ := exists_mem_frontier_infDist_compl_eq_dist hi hs
    obtain ⟨t,ht,h0⟩ := exists_between (max_lt hh (neg_neg_of_pos hw.pos))
    have ht1 := (max_lt_iff.mp ht).1
    have ht2 := (max_lt_iff.mp ht).2
    have hu : ray d (foot d x) t ∈ d.Ωᶜ := fun H => h0.not_ge
      (((hw.local_data _ hz t (abs_lt.mpr ⟨ht2,h0.trans hw.pos⟩)).2.1.mp H).le)
    have hle : |depth d x| ≤ dist x (ray d (foot d x) t) := by
      rw [ha]
      exact (infDist_le_dist_of_mem hf).trans (hg.ge.trans (infDist_le_dist_of_mem hu))
    have heq : dist x (ray d (foot d x) t) = |depth d x - t| := by
      conv_lhs => lhs; rw [he]
      rw [ray,ray,dist_eq_norm,add_sub_add_left_eq_sub,← sub_smul,norm_smul,Real.norm_eq_abs,
        inward_norm hd hz,mul_one]
    rw [heq,abs_of_neg hh,abs_of_neg (sub_neg.mpr ht1)] at hle
    linarith
  have hb : x ∈ frontier d.Ω := hd.isOpen.frontier_eq.symm ▸ ⟨hx,hi⟩
  exact hw.inside hd ((infDist_zero_of_mem hb).trans_lt hw.pos) hx

lemma wall_cover (hd : Geometry d) (hx : x ∈ d.closed) :
    ∃ z ∈ frontier d.Ω, ∃ n, Outward d.Ω z n ∧ x = z - bdryDist d x • n := by
  have hz := (foot_info hd x).1
  obtain ⟨n,hn⟩ := hd.domain.2.2.2 _ hz
  refine ⟨_,hz,n,hn,(foot_ray hd x).1.trans ?_⟩
  rw [ray,depth_eq hd hx,inward_eq hd hz hn,smul_neg,sub_eq_add_neg]
end Corner.LogBounds
