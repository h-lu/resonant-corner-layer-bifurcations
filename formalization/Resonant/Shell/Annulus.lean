module
public import Resonant.Shell.Radial

@[expose] public noncomputable section
namespace Corner.Shell
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {N l k n : ℕ} {v : Normal} {d e : Data N} {x y z : E N} {p q : Field N}
  {U R V : Family N} {a b c h r s t L A I : ℝ} {χ : Line} {H : ℕ → ℝ}

def direction (x : E N) := ‖x‖⁻¹ • x

lemma direction_mem (hx : x ≠ 0) : direction x ∈ sphere N := by
  rw [unit_iff,direction,norm_smul,Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

lemma radial (hx : x ≠ 0) : ‖x‖ • direction x = x := by
  rw [direction,smul_inv_smul₀ (norm_ne_zero_iff.mpr hx)]

lemma unit_connected (hN : 2 ≤ N) : IsConnected (sphere N) := by
  have hr : 1 < Module.rank ℝ (E N) := by
    apply Module.one_lt_rank_of_one_lt_finrank
    simpa using (show 1 < N from hN)
  simpa [sphere,Metric.sphere,dist_zero_right] using
    isConnected_sphere hr (0 : E N) (show (0:ℝ) ≤ 1 by norm_num)

lemma annulus :
    (shell N).Ω = (fun z : ℝ × E N => z.1 • z.2) ''
      (Ioo (1/2 : ℝ) (3/2) ×ˢ sphere N) := by
  ext x
  constructor
  · rintro ⟨hx,hx'⟩
    have h0 : x ≠ 0 := norm_pos_iff.mp (by linarith)
    exact ⟨(‖x‖,direction x),⟨⟨hx,hx'⟩,direction_mem h0⟩,radial h0⟩
  rintro ⟨⟨t,y⟩,⟨⟨ht,ht'⟩,hy⟩,rfl⟩
  change 1/2 < ‖t • y‖ ∧ ‖t • y‖ < 3/2
  change 1/2 < t at ht
  rw [norm_smul,unit_iff.mp hy,mul_one,Real.norm_of_nonneg (by linarith)]
  exact ⟨ht,ht'⟩

lemma connected (hN : 2 ≤ N) : IsConnected (shell N).Ω := by
  rw [annulus]
  exact ((isConnected_Ioo (show (1:ℝ)/2 < 3/2 by norm_num)).prod
    (unit_connected hN)).image _ (continuous_fst.smul continuous_snd).continuousOn

lemma inside : sphere N ⊆ (shell N).Ω := by
  intro x hx
  change 1/2 < ‖x‖ ∧ ‖x‖ < 3/2
  rw [unit_iff.mp hx]
  norm_num

lemma shell_open : IsOpen (shell N).Ω :=
  isOpen_Ioo.preimage (continuous_norm (E := E N))

lemma closed_bounds (hx : x ∈ (shell N).closed) : 1/2 ≤ ‖x‖ ∧ ‖x‖ ≤ 3/2 :=
  closure_minimal (s := (shell N).Ω) (t := (fun y : E N => ‖y‖) ⁻¹' Icc (1/2) (3/2))
    (fun _ h => ⟨h.1.le,h.2.le⟩) (isClosed_Icc.preimage continuous_norm) hx

lemma closed_ne (hx : x ∈ (shell N).closed) : x ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (closed_bounds hx).1)

lemma boundary (hx : x ∈ frontier (shell N).Ω) : ‖x‖ = 1/2 ∨ ‖x‖ = 3/2 := by
  have hn := hx.2
  rw [shell_open.interior_eq] at hn
  obtain ⟨hl,hu⟩ := closed_bounds hx.1
  exact or_iff_not_imp_left.mpr fun h => hu.eq_or_lt.resolve_right
    fun h' => hn ⟨hl.lt_of_ne (Ne.symm h),h'⟩

lemma outward (hx : x ∈ frontier (shell N).Ω) : ∃ n, Outward (shell N).Ω x n := by
  have nx := closed_ne hx.1
  have hs : ContDiffAt ℝ ∞ (fun y : E N => ‖y‖) x := contDiffAt_id.norm ℝ nx
  have hg : ∀ a : ℝ, gradient (fun y : E N => ‖y‖-a) x ≠ 0 := by
    intro a
    rw [gradient_radial nx]
    exact smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr nx)) nx
  rcases boundary hx with he|he
  · let f := fun z : E N => ‖z‖-1/2
    have hneg : gradient (fun y => -f y) x = -gradient f x := by
      apply (InnerProductSpace.toDual ℝ (E N)).injective
      rw [toDual_gradient,map_neg,toDual_gradient,fderiv_fun_neg]
    refine ⟨_,fun y => -f y,(hs.sub contDiffAt_const).neg,by simp [f,he],
      by rw [hneg]; exact neg_ne_zero.mpr (hg _),?_,rfl⟩
    filter_upwards [(continuous_norm.continuousAt (x := x)).eventually (gt_mem_nhds
      (show ‖x‖ < 3/2 by rw [he]; norm_num))] with y hy
    change (1/2 < ‖y‖ ∧ ‖y‖ < 3/2) ↔ -(‖y‖ - 1/2) < 0
    simp only [and_iff_left hy,neg_lt_zero,sub_pos]
  · refine ⟨_,fun y => ‖y‖-3/2,hs.sub contDiffAt_const,sub_eq_zero.mpr he,hg _,?_,rfl⟩
    filter_upwards [(continuous_norm.continuousAt (x := x)).eventually (lt_mem_nhds
      (show 1/2 < ‖x‖ by rw [he]; norm_num))] with y hy
    change (1/2 < ‖y‖ ∧ ‖y‖ < 3/2) ↔ ‖y‖ - 3/2 < 0
    simp only [and_iff_right hy,sub_neg]

lemma domain (hN : 2 ≤ N) : Domain (shell N).Ω := by
  refine ⟨shell_open,(isBounded_ball (x := (0 : E N)) (r := 3/2)).subset ?_,
    connected hN,fun _ => outward⟩
  intro x hx
  rw [mem_ball,dist_zero_right]
  exact hx.2

end Corner.Shell
