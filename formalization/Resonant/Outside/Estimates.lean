module
public import Resonant.Outside.Trace

/-! Quantitative estimates along a compact parameter interval. -/
public noncomputable section
namespace Corner.Outside
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti Physical
open scoped ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
variable {N : ℕ} {d : Data N} {hd : Geometry d} {h : ℝ} {u v : Field N}
variable {z w : Space hd} {F : Field N}
set_option maxHeartbeats 900000
open Nonlinear
variable {c C : ℝ} {U : Field N}
variable {x y : E N} {K R : ℝ}
variable {D B θ r : ℝ} {M : ℕ}
variable {f : Field N} {e a : E N} {k : ℕ}
variable {δ s t : ℝ} {I : Set ℝ}

lemma derivative_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : ℝ → F} (hc : Convex ℝ I)
    (hd : ∀ x ∈ I, ∃ v, HasDerivAt p v x ∧ ‖v‖ ≤ δ) (hs : s ∈ I) (ht : t ∈ I) :
    ‖p t - p s‖ ≤ δ * |t-s| := by
  rw [← Real.norm_eq_abs]
  refine hc.norm_image_sub_le_of_norm_deriv_le (fun x hx => ?_) (fun x hx => ?_) hs ht
  · obtain ⟨v,hv,_⟩ := hd x hx
    exact hv.differentiableAt
  · obtain ⟨v,hv,he⟩ := hd x hx
    rw [hv.deriv]
    exact he

lemma distance_bound {p : ℝ → E N} (he : ‖e‖ = 1) (hc : Convex ℝ I)
    (hd : ∀ x ∈ I, ∃ v, HasDerivAt p v x ∧ ‖v-e‖ ≤ 1/2) (hs : s ∈ I) (ht : t ∈ I) :
    |t-s|/2 ≤ dist (p t) (p s) := by
  have hb : ‖(p t - t • e)-(p s - s • e)‖ ≤ 1/2*|t-s| := by
    apply derivative_bound (p := fun x => p x - x • e) hc _ hs ht
    intro x hx
    obtain ⟨v,hv,he⟩ := hd x hx
    have h : HasDerivAt (fun y : ℝ => y • e) e x := by
      simpa using (hasDerivAt_id' x).smul_const e
    exact ⟨v-e,hv.sub h,he⟩
  rw [dist_eq_norm]
  have hu := norm_sub_le (p t - p s) ((p t - t • e)-(p s - s • e))
  rw [show p t - p s - ((p t - t • e)-(p s - s • e)) = (t-s) • e by
      rw [sub_smul]; abel,norm_smul,he,Real.norm_eq_abs,mul_one] at hu
  linarith

lemma sample_times (hh : 0 < h) (i : Fin k) :
    4*(i.val:ℝ)*h ∈ Icc 0 (4*(k:ℝ)*h) := by
  refine ⟨by positivity,mul_le_mul_of_nonneg_right ?_ hh.le⟩
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr i.isLt.le) (by norm_num)

lemma sample_dist (hh : 0 < h) (i j : Fin k) (hij : i ≠ j) :
    2*h ≤ |4*(i.val:ℝ)*h-4*(j.val:ℝ)*h|/2 := by
  have hsep : 1 ≤ |(i.val:ℝ) - (j.val:ℝ)| := by
    rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun h => hij (Fin.ext h)) with h | h
    · have h' : (i.val:ℝ)+1 ≤ (j.val:ℝ) := by exact_mod_cast h
      exact le_trans (by linarith : 1 ≤ -((i.val:ℝ) - (j.val:ℝ))) (neg_le_abs _)
    · have h' : (j.val:ℝ)+1 ≤ (i.val:ℝ) := by exact_mod_cast h
      exact le_trans (by linarith : 1 ≤ (i.val:ℝ) - (j.val:ℝ)) (le_abs_self _)
  rw [← sub_mul,← mul_sub,abs_mul,abs_mul,abs_of_pos hh,abs_of_pos (by norm_num : (0:ℝ)<4)]
  nlinarith

end Corner.Outside
