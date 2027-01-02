module
public import Resonant.Zoom.Rate

@[expose] public noncomputable section
namespace Corner.Zoom
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical Up
open scoped Classical ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N n : ℕ} {d : Data N} {hd : Geometry d} {O : Opens (E N)} {Ω : Set (E N)}
variable {x y e a : E N} {r s : ℝ} {f g u : Field N} {F Φ : E N → E N}
variable {ι : Type} {l : Filter ι} {A P Q : ι → Field N}

open Outside
variable {U : Ultrafilter ι} {b a : ι → E N} {r h c : ι → ℝ}

variable {B θ : ℝ} {M : ℕ}

variable {v : Normal} {κ C ρ : ℝ} {W : Line} {D' : Set (E N)} {R : Family N}



/-- On a unit ball a point with positive value can be compared to an
interior point with at least that value and controlled Laplacian. -/
lemma raise_point (hC : 0 < C) (h0 : 0 < f 0)
    (hf : ∀ z, ‖z‖ ≤ 1 → ContDiffAt ℝ 2 f z ∧ |f z| ≤ C) :
    ∃ z, ‖z‖ ≤ 1 ∧ f 0 ≤ f z ∧ Lap f z ≤ C*(2*N) := by
  let p := fun z : E N => C * ‖z‖^2
  have hp : ContDiff ℝ 2 p := contDiff_const.mul (contDiff_id.norm_sq ℝ)
  have ha : ContinuousOn (f-p) (closedBall 0 1) := fun z hz =>
    ((hf z (mem_closedBall_zero_iff.mp hz)).1.sub hp.contDiffAt).continuousAt.continuousWithinAt
  have hz := mem_closedBall_self (x := (0:E N)) zero_le_one
  obtain ⟨z,hz',hm⟩ := (isCompact_closedBall ..).exists_isMaxOn ⟨0,hz⟩ ha
  have hn := mem_closedBall_zero_iff.mp hz'
  have he : f 0 ≤ f z - C * ‖z‖^2 := by simpa [p] using (show (f-p) 0 ≤ (f-p) z from hm hz)
  have hlt : ‖z‖ < 1 := hn.lt_of_ne fun h => by
    rw [h,one_pow,mul_one] at he
    linarith [(abs_le.mp (hf z hn).2).2]
  have hl := lap_nonpos ((hf _ hn).1.sub (hp.contDiffAt (x := z)))
    (hm.isLocalMax (closedBall_mem_nhds_of_mem (mem_ball_zero_iff.mpr hlt)))
  refine ⟨z,hn,he.trans (sub_le_self _ (by positivity)),?_⟩
  have hL : Lap p z = C*(2*N) :=
    (lap_mul C (contDiff_id.norm_sq ℝ).contDiffAt).trans (by simp only [id_eq,lap_norm2])
  have heq : Lap (f-p) z = Lap f z - Lap p z := (hf z hn).1.laplacian_sub hp.contDiffAt
  change Lap (f-p) z ≤ 0 at hl
  rw [heq,hL] at hl
  exact sub_nonpos.mp hl

lemma unit_gain {K L : ℝ} (hC : 0 < C) (hK : 0 < K) (hL : 0 ≤ L)
    (hf : ∀ z, ‖z‖ ≤ 1 → ContDiffAt ℝ 2 f (x+z) ∧ |f (x+z)| ≤ C ∧
      ∀ a : ℝ, |a| = 1 → 0 < a*f (x+z) → K * (a*f (x+z)) ≤ a*Lap f (x+z) + L) :
    K * |f x| ≤ C*(2*N) + L := by
  by_cases h0 : f x = 0
  · rw [h0,abs_zero,mul_zero]
    positivity
  obtain ⟨a,ha,hax⟩ : ∃ a : ℝ, |a| = 1 ∧ a*f x = |f x| := by
    rcases lt_or_gt_of_ne h0 with h|h
    · exact ⟨-1,by norm_num,by simp [abs_of_neg h]⟩
    · exact ⟨1,by simp,by simp [abs_of_pos h]⟩
  let g := fun z => a*f (x+z)
  have hg : 0 < g 0 := by simpa [g,hax] using abs_pos.mpr h0
  have hs (z) (hz : ‖z‖ ≤ 1) : ContDiffAt ℝ 2 (fun w => f (x+w)) z :=
    (hf z hz).1.comp (f := fun w => x+w) z (by fun_prop)
  obtain ⟨z,hz,he,hl⟩ := raise_point hC hg (fun z hz =>
    ⟨contDiffAt_const.mul (hs z hz),by simpa [g,abs_mul,ha] using (hf _ hz).2.1⟩)
  have h := (hf z hz).2.2 a ha (hg.trans_le he)
  unfold g at he hl
  rw [add_zero,hax] at he
  rw [lap_mul _ (hs z hz),lap_translate] at hl
  exact (mul_le_mul_of_nonneg_left he hK.le).trans (h.trans (add_le_add_left hl _))



lemma Window.change (W : Window l d a h) (L : ℝ) :
    ∃ K > 0, ∀ᶠ i in l, ∀ x, ‖x‖ ≤ L →
      weight d (h i) (a i) ≤ weight d (h i) (a i+h i • x) + K := by
  have hg := W.geom.gap_smooth
  obtain ⟨K,hK⟩ := W.geom.compact.exists_bound_of_continuousOn
    (show ContinuousOn (fderiv ℝ d.q) d.closed from fun _ hx =>
      ((hg _ hx).continuousAt_fderiv (by simp)).continuousWithinAt)
  refine ⟨(|K|+1)*|L|+1,by positivity,?_⟩
  filter_upwards [W.inside |L|,W.pos] with i hi hh x hx
  have he : ‖zoom (a i) (h i) d.q x - zoom (a i) (h i) d.q 0‖ ≤
      (h i*(|K|+1))*‖x-0‖ := by
    apply (convex_closedBall (0:E N) |L|).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      _ _ (mem_closedBall_self (abs_nonneg L)) (mem_closedBall_zero_iff.mpr (hx.trans (le_abs_self L)))
    · intro z hz
      exact ((hg _ (subset_closure (hi z (mem_closedBall_zero_iff.mp hz)))).comp
        (f := fun w => a i+h i • w) z (by fun_prop)).differentiableAt (by simp)
    · intro z hz
      rw [fd_zoom,norm_smul,Real.norm_eq_abs,abs_of_pos hh]
      exact mul_le_mul_of_nonneg_left ((hK _ (subset_closure (hi z
        (mem_closedBall_zero_iff.mp hz)))).trans (by linarith [le_abs_self K])) hh.le
  simp only [zoom,smul_zero,add_zero,sub_zero,Real.norm_eq_abs] at he
  rw [abs_sub_comm] at he
  have hl := (abs_sub_abs_le_abs_sub _ _).trans (he.trans (mul_le_mul_of_nonneg_left
    (hx.trans (le_abs_self L)) (by positivity)))
  simp only [weight]
  field_simp
  linarith

end Corner.Zoom

