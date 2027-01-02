module
public import Resonant.Reflecting.Distance

@[expose] public noncomputable section
namespace Corner.Reflecting
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Up Flatten
variable {N : ℕ} {d e : Data N} {x y z a n : E N} {u w f g p q : Field N}
  {i j k : ℕ} {ρ r s t C K ε : ℝ}

/-- The last inequality bounds outward chords by the curvature allowance
provided by the derivative of the weight. -/
structure Weight (d : Data N) (p : Field N) (C : ℝ) : Prop where
  domain : Geometry d
  point : ∀ x ∈ d.closed, Vertex p x C
  edge : ∀ x ∈ frontier d.Ω, ∃ n, Outward d.Ω x n ∧ 0 < fderiv ℝ p x n ∧
    ∀ y ∈ d.closed, 12 * ⟪n,y-x⟫ ≤ fderiv ℝ p x n * (dist x y)^2

lemma normal_arith {D b t : ℝ} (hr : 0 < r) (hs : r ≤ ρ) (hD : 0 < D)
    (hb : 0 ≤ b) (hb' : b ≤ 6) (ht : -(D*r) ≤ 12*t) :
    0 < (4*ρ - 2*r)*t*b + arc ρ r * D := by
  have hρ := hr.trans_le hs
  have he : 0 ≤ (4*ρ - 2*r)*b := mul_nonneg (by linarith) hb
  have he' : (4*ρ - 2*r)*b ≤ 24*ρ := by nlinarith
  have h₁ := mul_le_mul_of_nonneg_left ht he
  have h₂ := mul_le_mul_of_nonneg_right he' (mul_pos hD hr).le
  have h₃ := mul_le_mul_of_nonneg_right (arc_lower hr.le hs) hD.le
  linarith only [h₁,h₂,h₃,mul_pos (mul_pos hρ hr) hD]

lemma boundary (H : Weight d p C) (hx : x ∈ frontier d.Ω) (hy : y ∈ d.closed)
    (hne : x ≠ y) (hs : dist x y < ρ) (hf : ClassicalField d f) (g : Field N) :
    ∃ z ∈ d.Ω, dist z y < ρ ∧ score f g p ρ (x,y) < score f g p ρ (z,y) := by
  obtain ⟨n,hn,hD,he⟩ := H.edge x hx
  have hx' := frontier_subset_closure hx
  have h₁ := H.point _ hx'
  have h₂ := H.point _ hy
  have hr := dist_pos.mpr hne
  obtain ⟨hc,hc'⟩ := normal_test hne ((hf.1 _ hx').differentiableAt (by simp))
    (h₁.smooth.differentiableAt (by simp)) g ρ n
  have ht : fderiv ℝ (test f g p ρ y) x n < 0 := by
    rw [hc',hf.2 x hx n hn,zero_sub,neg_lt_zero]
    apply normal_arith hr hs.le hD (by linarith [h₁.lower,h₂.lower]) (by linarith [h₁.upper,h₂.upper])
    rw [← mul_le_mul_iff_right₀ hr]
    linarith only [he y hy,radius_eq hne n]
  obtain ⟨b,hb,hb₀,hb₁,hb₂,rfl⟩ := hn
  rw [map_smul,smul_eq_mul] at ht
  have hh := neg_of_mul_neg_right ht (inv_nonneg.mpr (norm_nonneg _))
  have ho : ∀ᶠ z in 𝓝 x, z ∈ d.Ω ∩ ball y ρ ↔ b z < 0 := by
    filter_upwards [hb₂,isOpen_ball.eventually_mem (mem_ball.mpr hs)] with z hz hz'
    exact (and_iff_left hz').trans hz
  obtain ⟨z,⟨hz,hz'⟩,hl⟩ := inward_improves (hb.differentiableAt (by simp)) ho hb₀ hb₁ hc hh
  exact ⟨z,hz,mem_ball.mp hz',by rwa [← test_eq,← test_eq]⟩

end Corner.Reflecting
