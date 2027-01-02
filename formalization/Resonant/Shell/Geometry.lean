module
public import Resonant.Shell.Annulus

@[expose] public noncomputable section
namespace Corner.Shell
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {N l k n : ℕ} {v : Normal} {d e : Data N} {x y z : E N} {p q : Field N}
  {U R V : Family N} {a b c h r s t L A I : ℝ} {χ : Line} {H : ℕ → ℝ}

lemma radial_dist (hx : x ≠ 0) : dist x (direction x) = |‖x‖-1| := by
  rw [dist_eq_norm, show x - direction x = (‖x‖-1) • direction x by
    rw [sub_smul,one_smul,radial hx]]
  rw [norm_smul,unit_iff.mp (direction_mem hx),mul_one,Real.norm_eq_abs]

lemma unique_foot (hx : x ≠ 0) (hy : y ∈ sphere N) (he : dist x y = |‖x‖ - 1|) :
    y = direction x := by
  have he' := congrArg (fun t : ℝ => t^2) he
  rw [dist_eq_norm,norm_sub_sq_real,sq_abs,unit_iff.mp hy] at he'
  have hu : inner ℝ x y = ‖x‖*‖y‖ := by rw [unit_iff.mp hy]; linarith
  have hc := inner_eq_norm_mul_iff_real.mp hu
  rw [unit_iff.mp hy,one_smul] at hc
  exact (inv_smul_smul₀ (norm_ne_zero_iff.mpr hx) y).symm.trans
    (congrArg (fun w => ‖x‖⁻¹ • w) hc.symm)

lemma radial_tube (hz : z ∈ sphere N) (ht : -1 < t) :
    ‖(shell N).atR z t‖ = 1+t ∧ direction ((shell N).atR z t) = z := by
  have hp : 0 < 1+t := by linarith
  have he : ‖(shell N).atR z t‖ = 1+t := by
    rw [atR hz,norm_smul,unit_iff.mp hz,mul_one,Real.norm_of_nonneg hp.le]
  refine ⟨he,?_⟩
  rw [direction,he,atR hz,inv_smul_smul₀ hp.ne']

lemma tubular (hN : 2 ≤ N) : Tubular (shell N) := by
  refine ⟨show 0 < (1/5:ℝ) by norm_num,1/3,show (1:ℝ)/5 < 1/3 by norm_num,
    (fun x => ‖x‖ - 1),direction,?_,?_⟩
  · rw [surface]
    intro x hx
    have hd : |‖x‖-1| ≤ infDist x (sphere N) := by
      rw [le_infDist (unit_connected hN).nonempty]
      intro y hy
      simpa only [dist_eq_norm,unit_iff.mp hy] using abs_norm_sub_norm_le x y
    obtain ⟨hl,hu⟩ := abs_lt.mp (hd.trans_lt hx)
    have hn : x ≠ 0 := norm_pos_iff.mp (by linarith)
    have hs : ContDiffAt ℝ ∞ (fun y : E N => ‖y‖) x := contDiffAt_id.norm ℝ hn
    refine ⟨⟨by linarith,by linarith⟩,hs.sub contDiffAt_const,
      (hs.inv (norm_ne_zero_iff.mpr hn)).smul contDiffAt_id,direction_mem hn,?_,
      hd.antisymm ((infDist_le_dist_of_mem (direction_mem hn)).trans_eq (radial_dist hn)),
      fun y hy he => unique_foot hn hy he,Iff.rfl⟩
    rw [atR (direction_mem hn),add_sub_cancel,radial hn]
  · rw [surface]
    intro z hz t ht
    obtain ⟨he,hf⟩ := radial_tube hz (show -1 < t by linarith [(abs_lt.mp ht).1])
    exact ⟨by dsimp; rw [he]; ring,hf⟩

theorem geometry (hN : 2 ≤ N) : Geometry (shell N) := by
  refine ⟨hN,domain hN,fun _ _ => contDiffAt_const,
    fun _ hx => (contDiffAt_id.norm ℝ (closed_ne hx)).sub contDiffAt_const,
    ?_,?_,?_,?_,tubular hN⟩
  · rw [surface]; exact (unit_connected hN).nonempty
  · rw [surface]
    simpa [sphere,Metric.sphere] using isCompact_sphere (0 : E N) 1
  · rw [surface]; exact inside
  rw [surface]
  exact fun x hx => (kappa hx).symm ▸ zero_lt_one

end Corner.Shell
