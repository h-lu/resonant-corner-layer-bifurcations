module
public import Resonant.Locality.Segments

@[expose] public noncomputable section
namespace Corner.Locality
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open MeasureTheory TopologicalSpace Physical Outside Nonlinear Folds Reduce Away
open scoped RealInnerProductSpace
variable {N : ℕ} {d e : Data N} {B B' : Base N} {x y z : E N} {D Ω T : Set (E N)} {U V F G : Family N}
  {v : Normal} {u w f g φ ψ : Field N} {i j k n : ℕ} {a b c h r s t : ℝ}
  {ι : Type} {R : Regime ι} {S : Set ℝ} {α β : ι → ℝ} {Y W : ι → Field N} {p q : ι → X B}


lemma remainder_bound (hs : Smooth d.closed f) (h₂ : SpatialBound d.closed f 2 b)
    (he : segment ℝ x y ⊆ d.Ω) :
    |f y - f x - fderiv ℝ f x (y - x)| ≤ b * ‖y-x‖ * ‖y-x‖ := by
  have hc := convex_segment x y (𝕜 := ℝ)
  have hh (z) (hz : z ∈ segment ℝ x y) := hs z (subset_closure (he hz))
  have hp : 0 ≤ b := (norm_nonneg _).trans (h₂ x (subset_closure (he (left_mem_segment ..))))
  have hm (z) (hz : z ∈ segment ℝ x y) : ‖z-x‖ ≤ ‖y-x‖ := by
    have hi := (convex_closedBall x (dist y x)).segment_subset (mem_closedBall_self dist_nonneg)
      (show y ∈ closedBall x (dist y x) from mem_closedBall.mpr le_rfl) hz
    simpa only [mem_closedBall,dist_eq_norm] using hi
  rw [← Real.norm_eq_abs]
  refine hc.norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ) (f := f)
    (fun z hz => (hh z hz).differentiableAt (by simp)) ?_ (left_mem_segment ..) (right_mem_segment ..)
  intro z hz
  refine le_trans (hc.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fderiv ℝ f)
    (fun w hw => ((hh w hw).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))
    (C := b) ?_ (left_mem_segment ..) hz) (mul_le_mul_of_nonneg_left (hm _ hz) hp)
  intro w hw
  rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
  exact h₂ w (subset_closure (he hw))

lemma directional (hs : Smooth d.closed f) (h₀ : SupLE d f a) (h₂ : SpatialBound d.closed f 2 b)
    (hr : 0 < r) (he : segment ℝ x (x+r • y) ⊆ d.Ω) :
    |fderiv ℝ f x y| ≤ 2*a/r + r*b*‖y‖^2 := by
  have hh := remainder_bound hs h₂ he
  rw [add_sub_cancel_left,map_smul,smul_eq_mul,norm_smul,Real.norm_of_nonneg hr.le] at hh
  have ht := (abs_sub _ _).trans (add_le_add (h₀ _ (subset_closure (he (right_mem_segment ..))))
    (h₀ _ (subset_closure (he (left_mem_segment ..)))))
  apply le_of_mul_le_mul_left _ hr
  rw [← abs_of_pos hr,← abs_mul,abs_of_pos hr,mul_add,mul_div_cancel₀ _ hr.ne']
  rcases le_total 0 (r * fderiv ℝ f x y) with h|h
  · rw [abs_of_nonneg h]; linarith [(abs_le.mp hh).1,(abs_le.mp ht).2]
  rw [abs_of_nonpos h]; linarith [(abs_le.mp hh).2,(abs_le.mp ht).1]

lemma slope (hd : Geometry d) (z : E N) :
    ∃ C > 0, ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ f, Smooth d.closed f → ∀ a b,
      SupLE d f a → SpatialBound d.closed f 2 b →
      SupLE d (fun x => fderiv ℝ f x z) (4*a/r+r*b*C) := by
  obtain ⟨C,hC,h⟩ := steps hd z
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_mem_nhdsWithin] with r he hr f hs a b h₀ h₂
  apply le_closed hd (f := fun x => |fderiv ℝ f x z|) (g := fun _ => 4*a/r+r*b*C)
    (fun x hx => (((hs _ hx).continuousAt_fderiv (by simp)).clm_apply continuousAt_const).abs.continuousWithinAt)
    continuousOn_const
  filter_upwards [ae_restrict_mem hd.isOpen.measurableSet] with x hx
  obtain ⟨y,hy,h₁,h₃⟩ := he x (subset_closure hx) hx
  have hp : 0 ≤ b := (norm_nonneg _).trans (h₂ x (subset_closure hx))
  have hr' : 0 < r := hr
  change |fderiv ℝ f x z| ≤ _
  have hg := directional hs h₀ h₂ hr' h₁
  have ht := directional hs h₀ h₂ hr' h₃
  rw [map_add] at hg
  have hh := abs_sub (fderiv ℝ f x y + fderiv ℝ f x z) (fderiv ℝ f x y)
  rw [add_sub_cancel_left] at hh
  rw [show 4*a/r = 2*a/r + 2*a/r by ring]
  linarith only [hh,hg,ht,mul_le_mul_of_nonneg_left hy (mul_nonneg hr'.le hp)]

end Corner.Locality
