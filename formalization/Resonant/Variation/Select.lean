module
public import Resonant.Variation.Small

/-! The minimum stays in the interior of the squared contour and
the real odd factor converges to one on the smaller window. -/
@[expose] public noncomputable section
namespace Corner.Variation
open MeasureTheory Set Filter Topology Metric
open scoped ContDiff NNReal Real ComplexConjugate
set_option autoImplicit false
variable {f : ℂ → ℂ} {x w : ℂ} {r R : ℝ}
variable {t a d h C : ℝ} {g : ℝ → ℂ} {F : ℝ → ℂ → ℂ}
variable {I : Set ℝ} {m : Line}
variable {ι : Type} {H : ℕ → ℝ} {S : ℕ → Set ℝ} {p b P₀ : ℝ}
    {μ : ℕ → ι → VarLevel} {M : ℕ → ι → VarMinimum}
variable {B D q ε : ℝ}

lemma Estimates.close (hs : Estimates F m r R B D)
    (hr : 0 < r) (hR : 0 < R) (hB : 0 ≤ B) (hD : 0 ≤ D) (ht : |t| ≤ r)
    (hε : ε ≤ 1) (h₀ : loss R B * |m 0| < ε/4)
    (h₁ : rate R B D * |t| < ε/4) (he : ‖deriv (F 0) 0 - 2‖ ≤ ε) :
    |m t| < (R/2)^2/2 ∧ ‖factor F m t - 1‖ < ε := by
  have hm : |m t| ≤ |m 0| + D*|t| := by
    have h := diff_estimate hr ht (fun s hs' => (hs.disk s hs').1)
      (C := D) (fun s hs' => by rw [Real.norm_eq_abs]; exact hs.minimum s hs')
    rw [Real.norm_eq_abs] at h
    linarith [abs_sub_abs_le_abs_sub (m t) (m 0)]
  have hl : 0 ≤ loss R B := by unfold loss; positivity
  have hu : loss R B * |m t| + D*|t|/R < ε/2 := by
    rw [rate,add_mul,div_mul_eq_mul_div] at h₁
    linarith [mul_le_mul_of_nonneg_left hm hl]
  have hm' : |m t| < (R/2)^2/2 := by
    have hv : 8/R^2 * |m t| < 1 := by
      unfold loss at hu
      have : 0 ≤ 2*(B/R)/R^2 * |m t| := by positivity
      linarith [show 0 ≤ D*|t|/R by positivity]
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)] at hv
    linarith
  refine ⟨hm',?_⟩
  have h := factor_close hr hR ht hs.disk (hm'.trans (by nlinarith)) (hs.value _ ht)
    hs.slope he
  unfold loss at hu
  linarith [show 0 ≤ 8/R^2 * |m t| by positivity]

def NearOne (S : ℕ → Set ℝ) (μ : ℕ → ι → VarLevel) (M : ℕ → ι → VarMinimum) :=
  ∀ ε > (0:ℝ), ∀ᶠ i in atTop, ∀ j a, |a| < 1 → ∀ t ∈ S i,
    ‖factor (μ i j a) (M i j a) t - 1‖ < ε

lemma selection (hH : Down H) (h : AnalyticBounds H p b μ M) :
    ∀ᶠ q : ℝ in atTop, p < q ∧ Setup H p b μ M (smallWindow H q) ∧
      NearOne (smallWindow H q) μ M := by
  obtain ⟨B,D,hB,hD,hs⟩ := estimates hH h
  obtain ⟨hl,hr⟩ := growth_loss hH b hB hD
  have ht := hr.tiny hH
  obtain ⟨_,_,_,hB'⟩ := hB
  obtain ⟨_,_,_,hD'⟩ := hD
  filter_upwards [eventually_gt_atTop p,ht] with q hq hq'
  have sub := smallWindow_sub hH hq.le
  have close (ε : ℝ) (he : 0 < ε) (he' : ε ≤ 1) :
      ∀ᶠ i in atTop, ∀ j a, |a| < 1 → ∀ t ∈ smallWindow H q i,
        |M i j a t| < (radius H b i)^2/2 ∧ ‖factor (μ i j a) (M i j a) t - 1‖ < ε := by
    filter_upwards [sub,hs,hB',hD',flat_tiny hl hH h (ε/4) (by positivity),
      hq' (ε/4) (by positivity),h.2.2.2 ε he] with i hsub hest hb hd hu hv hd' j a ha t ht
    have hp := Real.rpow_pos_of_pos (hH.1 i) p
    have hR := Real.rpow_pos_of_pos (hH.1 i) b
    refine (hest j a ha).close hp hR hb.1 hd.1 (hsub t ht) he' (hu j a ha) ?_ (hd' j a ha)
    apply lt_of_le_of_lt _ hv
    apply mul_le_mul_of_nonneg_left (le_of_lt ht)
    have h1 := hb.1
    have h2 := hd.1
    unfold rate loss
    positivity
  refine ⟨hq,⟨hH,h,sub,?_⟩,?_⟩
  · filter_upwards [sub,hs,close 1 zero_lt_one le_rfl] with i hsub hest hc j a ha
    exact ⟨smallWindow_open i,radius_pos hH b i,
      half_lt_self (Real.rpow_pos_of_pos (hH.1 _) _),
      fun t ht => (hest j a ha).disk t (hsub t ht),
      ⟨B i,fun t ht => (hest j a ha).value t (hsub t ht)⟩,
      fun t ht => (hc j a ha t ht).1⟩
  · intro ε he
    filter_upwards [close (min ε 1) (lt_min he zero_lt_one) (min_le_right ..)]
      with i hc j a ha t ht
    exact (hc j a ha t ht).2.trans_le (min_le_left ..)

end Corner.Variation
