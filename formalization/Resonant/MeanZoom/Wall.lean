module
public import Resonant.MeanZoom.Bounds
public import Resonant.LogBounds.Wall

@[expose] public noncomputable section
namespace Corner.MeanZoom
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped ContDiff RealInnerProductSpace NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Up Outside Zoom
variable {N n j k : ℕ} {d : Data N} {S : Set (Field N)} {D : Set (E N)}
  {x y e : E N} {f g u p : Field N} {s r₀ t ε : ℝ}
  {ι : Type} {l : Filter ι} {U : Ultrafilter ι} {A P Q : ι → Field N}
  {b a : ι → E N} {r h c : ι → ℝ} {B θ κ C ρ : ℝ} {M : ℕ} {v : Normal}
  {R : Refs N} {W : Jets N} {Y : Directions N}

open RefBuild
variable {χ : Line} {β : ℝ} {z ν : E N}

lemma slope_bound (hd : Geometry d) (hs : BoundedDirections d S) :
    ∃ A > 0, ∀ p ∈ S, ∀ z ∈ frontier d.Ω, ∀ ν, Outward d.Ω z ν →
      |fderiv ℝ (d.mean p).m z ν / RefBuild.rate d z| ≤ A := by
  obtain ⟨C,hC,hp⟩ := jets hs 1
  have ht : Smooth (off d) d.q := fun _ hx => hd.gap_smooth _ hx.1
  have hf : Smooth (off d) (fun x => |d.q x|) := off_abs ht (fun _ hx => hx.2)
  obtain ⟨K,hK⟩ := (wall_compact hd).exists_bound_of_continuousOn
    (show ContinuousOn (fderiv ℝ (fun x => |d.q x|)) (frontier d.Ω) from
      fun _ hz => ((hf _ (wall_off hd hz)).continuousAt_fderiv (by simp)).continuousWithinAt)
  have hr := rate_pos hd
  obtain ⟨L,hL⟩ := (wall_compact hd).exists_bound_of_continuousOn
    (show ContinuousOn (fun z => (RefBuild.rate d z)⁻¹) (frontier d.Ω) from
      fun _ hz => ((hr.1 _ (wall_off hd hz)).continuousAt.inv₀
        (hr.2 _ (wall_off hd hz)).ne').continuousWithinAt)
  refine ⟨(C+|K|)*|L|+1,by positivity,fun p hpi z hz ν hn => ?_⟩
  have hx := frontier_subset_closure hz
  have he : ‖ν‖ = 1 := by simpa only [inward_eq hd hz hn,norm_neg] using inward_norm hd hz
  have hi := hp _ hpi z hx
  rw [norm_iteratedFDeriv_one] at hi
  have hb : ‖fderiv ℝ (d.mean p).m z‖ ≤ C+|K| := by
    change ‖fderiv ℝ (fun x => p x + |d.q x|) z‖ ≤ _
    rw [fderiv_fun_add ((hs.1 _ hpi z hx).differentiableAt (by simp))
      ((hf _ (wall_off hd hz)).differentiableAt (by simp))]
    exact (norm_add_le _ _).trans (add_le_add hi ((hK _ hz).trans (le_abs_self _)))
  rw [div_eq_mul_inv,abs_mul,← Real.norm_eq_abs,← Real.norm_eq_abs]
  apply le_trans _ (le_add_of_nonneg_right zero_le_one)
  refine mul_le_mul ?_ ((hL z hz).trans (le_abs_self _)) (norm_nonneg _) (by positivity)
  exact ((ContinuousLinearMap.le_opNorm _ _).trans (by rw [he,mul_one]; exact hb))



lemma wall_bound (hd : Geometry d) (hs : BoundedDirections d S) (hc : Cut χ β) :
    ∃ A > 0, ∀ p ∈ S, ∀ z ∈ frontier d.Ω, ∀ ν, Outward d.Ω z ν → ∀ s ∈ Ico 0 β,
      ∀ t ∈ Ioc (0:ℝ) 1, |boundaryTerm (d.mean p) χ t z ν s| ≤ A*t := by
  obtain ⟨K,hK,hb⟩ := slope_bound hd hs
  obtain ⟨L,hL⟩ := (isCompact_Icc (a := 0) (b := β)).exists_bound_of_continuousOn
    hc.2.1.continuous.continuousOn
  refine ⟨(|L|+1)*K,by positivity,fun p hp z hz ν hn s hs t ht => ?_⟩
  have hχ : |χ s| ≤ |L|+1 := ((hL _ ⟨hs.1,hs.2.le⟩).trans
    (le_abs_self _)).trans (le_add_of_nonneg_right zero_le_one)
  have hε : t^(3/2:ℝ) ≤ t := by
    simpa using Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (by norm_num : (1:ℝ) ≤ 3/2)
  have ht' := ht.1
  unfold boundaryTerm
  dsimp only
  rw [abs_mul,abs_mul,abs_mul,abs_neg,abs_of_pos (by positivity : 0 < t^(3/2:ℝ)),
    abs_of_pos (Real.exp_pos _)]
  have hq := (rate_pos hd).2 z (wall_off hd hz)
  refine (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hq.le) hs.1) (by positivity)))).trans ?_
  rw [mul_comm _ t,← mul_assoc]
  exact mul_le_mul (mul_le_mul hε hχ (abs_nonneg _) ht.1.le) (hb _ hp _ hz _ hn)
    (abs_nonneg _) (by positivity)

lemma remainder_small (hC : 0 < C) (ht : t ∈ Ioc (0:ℝ) 1) (q : ℝ) :
    C*t^3/(t+|q|) ≤ C*t := by
  have hp := ht.1
  rw [div_le_iff₀ (by positivity),mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  rw [pow_succ, mul_comm (t^2)]
  exact mul_le_mul_of_nonneg_left ((sq_le ht.1.le ht.2).trans
    (le_add_of_nonneg_right (abs_nonneg _))) ht.1.le


end Corner.MeanZoom
