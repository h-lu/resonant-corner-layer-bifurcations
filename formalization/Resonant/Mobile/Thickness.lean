module
public import Resonant.Mobile.Crossing

@[expose] public noncomputable section
namespace Corner.Mobile
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 400000
variable {N : ℕ} {d e : Data N} {x y z : E N}
  {D Ω T : Set (E N)} {S : Set (Data N)} {U V : Refs N}
  {v : Normal} {u w f g φ ψ p q : Field N} {i j k n : ℕ} {a b c h r s t L K ε : ℝ}
  {Y : Directions N} {A : Corner.Jets N} {χ χb δ : Line} {Φ Ψ : E N → E N}
variable {ι : Type} {l : Filter ι} {P Q : ι → E N → E N} {X : ι → E N}
  {B : ι → Data N}
open Physical Outside

lemma linear (hd : Geometry d) (hy : y ∈ d.surface) (hr : r < d.r₀)
    (ht : |t| ≤ r) (hC : 0 < c)
    (h : ∀ x ∈ d.closed, ‖iteratedFDeriv ℝ 2 d.q x‖ ≤ c) :
    |d.q (d.atR y t) - t * d.κ y| ≤ c*r*|t| := by
  have hi := (ball_inside hd hy hr).trans subset_closure
  have hx : y ∈ closedBall y r := mem_closedBall_self ((abs_nonneg _).trans ht)
  have hx' : d.atR y t ∈ closedBall y r := by rwa [mem_closedBall,tube_distance hd hy]
  have hs := convex_closedBall y r
  have he : ∀ x ∈ closedBall y r, ‖fderiv ℝ d.q x - fderiv ℝ d.q y‖ ≤ c*r := by
    intro x h₁
    refine (hs.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := fderiv ℝ d.q) (C := c) (fun z hz =>
        ((hd.gap_smooth _ (hi hz)).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))
      (fun z hz => ?_) hx h₁).trans ?_
    · rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
      exact h z (hi hz)
    rw [← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (mem_closedBall.mp h₁) hC.le
  have h₁ := hs.norm_image_sub_le_of_norm_fderiv_le' (fun z hz =>
    (hd.gap_smooth _ (hi hz)).differentiableAt (by simp)) he hx hx'
  rw [hy.2,sub_zero,← dist_eq_norm (d.atR y t) y,tube_distance hd hy,show d.atR y t - y = t • d.normal y from
    add_sub_cancel_left ..,map_smul,smul_eq_mul,Zoom.direction_eq hd hy,
    Flatten.height_one (normal_norm hd hy),mul_one,Real.norm_eq_abs] at h₁
  exact h₁

lemma steep (hs : SmoothCompactData S) :
    ∃ b > 0, ∃ r > 0, ∀ d ∈ S, r < d.r₀ ∧
      ∀ y ∈ d.surface, ∀ t : ℝ, |t| ≤ r → b*|t| ≤ |d.q (d.atR y t)| := by
  obtain ⟨c,hc,h⟩ := hs.2.1
  obtain ⟨C,hC,h'⟩ := gaps hs 2
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min hc (show 0 < c/2/C by positivity))
  have hh := (lt_div_iff₀ hC).mp (lt_min_iff.mp hr').2
  refine ⟨c/2,half_pos hc,r,hr,fun d hd => ?_⟩
  have ha := (lt_min_iff.mp hr').1.trans_le (h d hd).1
  refine ⟨ha,fun y hy t ht => ?_⟩
  have he := linear (hs.1 _ hd) hy ha ht hC (h' _ hd)
  have hb := abs_sub_abs_le_abs_sub (t * d.κ y) (d.q (d.atR y t))
  rw [abs_sub_comm _ (d.q _),abs_mul,abs_of_pos ((hs.1 _ hd).positive _ hy)] at hb
  linarith only [he,hb,mul_le_mul_of_nonneg_left ((h _ hd).2 y hy) (abs_nonneg t),
    mul_le_mul_of_nonneg_right hh.le (abs_nonneg t)]

lemma thin (hs : SmoothCompactData S) :
    ∃ b > 0, ∃ c > 0, ∀ d ∈ S, ∀ x ∈ d.closed, |d.q x| ≤ c →
      x ∈ Locality.strip d d.surface (b*|d.q x|) := by
  obtain ⟨b,hb,r,hr,h⟩ := steep hs
  obtain ⟨c,hc,h'⟩ := away hs hr
  refine ⟨b⁻¹,inv_pos.mpr hb,c,hc,fun d hd x hx hq => ?_⟩
  obtain ⟨T⟩ := collar (hs.1 _ hd)
  have hi := h' _ hd _ hx hq
  obtain ⟨_,_,_,hy,he,hρ,_⟩ := T.local_info _ (hi.trans ((h _ hd).1.trans T.radius))
  refine ⟨_,hy,_,abs_le.mp ((le_inv_mul_iff₀ hb).mpr ?_),he⟩
  have h₁ := (h _ hd).2 _ hy _ (hρ.trans_lt hi).le
  rwa [← he] at h₁

lemma thickness (hs : SmoothCompactData S) (ha : 0 < a) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ d ∈ S, ∀ x ∈ d.closed, |d.q x| ≤ a*h →
      x ∈ Locality.strip d d.surface (C*h) := by
  obtain ⟨b,hb,c,hc,h⟩ := thin hs
  refine ⟨b*a,mul_pos hb ha,?_⟩
  filter_upwards [Ioo_mem_nhdsGT (div_pos hc ha)] with t ht d hd x hx hq
  have h₁ : |d.q x| ≤ c := hq.trans (by rw [mul_comm]; exact ((lt_div_iff₀ ha).mp ht.2).le)
  obtain ⟨y,hy,r,hr,he⟩ := h _ hd _ hx h₁
  rw [mul_assoc]
  exact ⟨y,hy,r,abs_le.mp ((abs_le.mpr hr).trans (mul_le_mul_of_nonneg_left hq hb.le)),he⟩


end Corner.Mobile
