module
public import Resonant.Reflecting.Maximum

@[expose] public noncomputable section
namespace Corner.Reflecting
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Up Flatten
variable {N : ℕ} {d e : Data N} {x y z a n : E N} {u w f g p q : Field N}
  {i j k : ℕ} {ρ r s t C K ε : ℝ}

lemma comparison (H : Weight d p C) (hf : ClassicalField d f) (hρ : ρ ≤ 1)
    (ht : C*ρ ≤ 1/10) (hu : ∀ x ∈ d.closed, |f x| ≤ ρ^2)
    (hl : ∀ x ∈ d.closed, |Lap f x| ≤ 1)
    (hx : x ∈ d.closed) (hy : y ∈ d.closed) (hs : dist x y ≤ ρ) :
    f x - f y ≤ 24*ρ*dist x y := by
  have h := maximum H hf (classical_scale hf (-1)) hρ ht (by intros; simp)
    (fun z hz => ⟨(le_abs_self _).trans (hu _ hz),(abs_le.mp (hl _ hz)).1⟩)
    (fun z hz => by
      rw [Zoom.lap_mul (-1) (hf.1 _ hz)]
      constructor <;> linarith [(abs_le.mp (hu _ hz)).1,(abs_le.mp (hl _ hz)).2]) hx hy hs
  have h₀ := dist_nonneg (x := x) (y := y)
  have hp : 0 ≤ arc ρ (dist x y) := (mul_nonneg
    (mul_nonneg (by norm_num) (h₀.trans hs)) h₀).trans (arc_lower h₀ hs)
  simp only [score] at h
  have hh : arc ρ (dist x y) ≤ 4*ρ*dist x y := sub_le_self _ (sq_nonneg _)
  linarith [mul_le_mul_of_nonneg_left (H.point x hx).upper hp,
    mul_le_mul_of_nonneg_left (H.point y hy).upper hp]

lemma gradient (H : Weight d p C) (hf : ClassicalField d f) (hr : 0 < ρ) (hρ : ρ ≤ 1)
    (ht : C*ρ ≤ 1/10) (hu : ∀ x ∈ d.closed, |f x| ≤ ρ^2)
    (hl : ∀ x ∈ d.closed, |Lap f x| ≤ 1) :
    ∀ x ∈ d.closed, ‖fderiv ℝ f x‖ ≤ 24*ρ := by
  intro x hx
  have : NeBot (𝓝[d.Ω] x) := mem_closure_iff_nhdsWithin_neBot.mp hx
  have hc := (hf.1 _ hx).continuousAt_fderiv (by simp)
  refine le_of_tendsto (hc.norm.continuousWithinAt (s := d.Ω)) ?_
  filter_upwards [eventually_mem_nhdsWithin] with y hy
  apply norm_fderiv_le_of_lip' ℝ (by positivity)
  filter_upwards [H.domain.isOpen.eventually_mem hy,closedBall_mem_nhds y hr] with z hz hs
  rw [Real.norm_eq_abs,← dist_eq_norm,abs_le]
  have h₁ := comparison H hf hρ ht hu hl (subset_closure hz) (subset_closure hy)
    (mem_closedBall.mp hs)
  have h₂ := comparison H hf hρ ht hu hl (subset_closure hy) (subset_closure hz)
    (by rw [dist_comm]; exact mem_closedBall.mp hs)
  rw [dist_comm] at h₂
  exact ⟨by linarith,h₁⟩

lemma gradient_scale (H : Weight d p C) (hf : ClassicalField d f) (hr : 0 < ρ) (hρ : ρ ≤ 1)
    (ht : C*ρ ≤ 1/10) (hK : 0 < K) (hu : ∀ x ∈ d.closed, |f x| ≤ K*ρ^2)
    (hl : ∀ x ∈ d.closed, |Lap f x| ≤ K) :
    ∀ x ∈ d.closed, ‖fderiv ℝ f x‖ ≤ K*(24*ρ) := by
  have h₁ : ∀ x ∈ d.closed, |K⁻¹*f x| ≤ ρ^2 := by
    intro x hx
    rw [abs_mul,abs_of_pos (inv_pos.mpr hK),inv_mul_le_iff₀ hK]
    exact hu x hx
  have h₂ : ∀ x ∈ d.closed, |Lap (fun z => K⁻¹*f z) x| ≤ 1 := by
    intro x hx
    rw [Zoom.lap_mul _ (hf.1 _ hx),abs_mul,abs_of_pos (inv_pos.mpr hK),inv_mul_le_iff₀ hK,mul_one]
    exact hl _ hx
  intro x hx
  have h := gradient H (classical_scale hf K⁻¹) hr hρ ht h₁ h₂ _ hx
  have hd := ((hf.1 _ hx).differentiableAt (by simp)).hasFDerivAt
  rw [(hd.const_mul K⁻¹).fderiv,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ hK] at h
  exact h

end Corner.Reflecting
