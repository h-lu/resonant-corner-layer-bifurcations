module
public import Resonant.InverseSquare.Sparse

@[expose] public noncomputable section
namespace Corner.InverseSquare
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Crossing
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {F : Bool → Line} {f g : Line} {a b x y h c r s t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
open Centers Azimuth
variable {K : Set ℝ} {U : ℝ → Levels} {σ τ : Bool} {l k d q : ℕ}
variable {H : Family}


lemma span (hf : Rising f c ε) (hc : 0 < c) (hδ : δ < c)
    (ha : a ∈ Ioo 0 ε) (hb : b ∈ Ioo 0 ε) (hab : a ≤ b)
    (hl : |f a| ≤ δ) (hr : |f b| ≤ δ) :
    (b-a)*c ≤ 2*b*δ := by
  have ht : Icc a b ⊆ Ioo 0 ε := Icc_subset_Ioo ha.1 hb.2
  have hd : ∀ᵐ t ∂volume.restrict (Icc a b), c/b ≤ deriv f t := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset ht hf.2,
      ae_restrict_mem measurableSet_Icc] with t h hh
    have hs := h ((hf.between hc hδ ha hb hh hl hr).trans hδ.le)
    exact (div_le_div_of_nonneg_left hc.le (ht hh).1 hh.2).trans
      ((div_le_iff₀' (ht hh).1).mpr hs)
  have hh := ac_bound (ac_sub hf.1 ha hb hab) hab hd
  rw [← mul_div_assoc,div_le_iff₀ hb.1] at hh
  refine hh.trans ?_
  have he : f b - f a ≤ 2*δ := by linarith [(abs_le.mp hl).1,(abs_le.mp hr).2]
  exact (mul_le_mul_of_nonneg_right he hb.1.le).trans_eq (by ring)

lemma bridge (hf : Rising f c ε) (hc : 0 < c) (he : h^8 < c/4)
    (hh : h ∈ Ioo 0 ε) (hx : x ∈ Ioo 0 ε) (hz : f x = 0) (hb : |f h| ≤ h^8) :
    |x-h| * c ≤ 4*x*h^8 ∧ h ≤ 2*x := by
  have hs : |f x| ≤ h^8 := by rw [hz,abs_zero]; positivity
  have h₀ := hh.1
  have hx₀ := hx.1
  rcases le_total x h with hl|hl
  · have hu := span hf hc (by linarith : h^8 < c) hx hh hl hs hb
    rw [abs_of_nonpos (sub_nonpos.mpr hl)]
    have hw : h ≤ 2*x := by
      apply le_of_mul_le_mul_right _ hc
      linarith only [hu,mul_lt_mul_of_pos_left he h₀]
    exact ⟨by linarith only [hu,mul_le_mul_of_nonneg_right hw (show 0 ≤ h^8 by positivity)],hw⟩
  have hu := span hf hc (by linarith : h^8 < c) hh hx hl hb hs
  rw [abs_of_nonneg (sub_nonneg.mpr hl)]
  exact ⟨hu.trans (by gcongr; norm_num),by linarith⟩

lemma square_distance (hc : 0 < c) (hh : 0 < h) (hx : 0 < x)
    (hu : |x-h| * c ≤ 4*x*h^8) (hb : h ≤ 2*x) :
    |(x^2)⁻¹ - (h^2)⁻¹| ≤ 12/c*h^6 := by
  have he : |(x^2)⁻¹ - (h^2)⁻¹| = |x-h| * (x+h)/(x^2*h^2) := by
    rw [abs_sub_comm,show (h^2)⁻¹ - (x^2)⁻¹ = (x-h)*(x+h)/(x^2*h^2) by field_simp; ring,
      abs_div,abs_mul,abs_of_pos (add_pos hx hh),abs_of_pos (by positivity : 0 < x^2*h^2)]
  rw [he,div_le_iff₀ (by positivity),div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hc,
    mul_right_comm]
  exact (mul_le_mul hu (show x+h ≤ 3*x by linarith) (by positivity) (by positivity)).trans_eq
    (by ring)


end Corner.InverseSquare
