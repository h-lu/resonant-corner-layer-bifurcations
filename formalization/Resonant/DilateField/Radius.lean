module
public import Resonant.DilateField.Rescale

@[expose] public noncomputable section
namespace Corner.DilateField
open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
open MovingJet RadialJet BlockSpeed
variable {k n m j l : ℕ} {x y u w : E k} {Φ Ψ : E k → ℝ} {F G Q : E k → E k}
    {a b c d s t r A B C H ε δ η ρ p : ℝ} {J K : E k →L[ℝ] E k} {tor : Bool}

lemma radius (L : ℝ) (hp : 2*(L+1) ≤ p) (hA : 0 < A) :
    ∀ᶠ H in 𝓝[>] (0:ℝ), ∀ t, Ends H p t → A < H^L / Real.sqrt |t| := by
  have h := Azimuth.small.const_mul A
  rw [mul_zero] at h
  filter_upwards [eventually_mem_nhdsWithin,Azimuth.small.eventually (Iic_mem_nhds zero_lt_one),
    h.eventually (gt_mem_nhds zero_lt_one)] with H hh h₁ h₂ t ht
  have hh' : 0 < H := hh
  have hs := Real.sqrt_pos.mpr (abs_pos.mpr (ht.nonzero hh'))
  have ha : Real.sqrt |t| ≤ H^(L+1) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,ht.1.trans ?_⟩
    rw [← Real.rpow_mul_natCast hh'.le]
    exact Real.rpow_le_rpow_of_exponent_ge hh' h₁ (by push_cast; linarith)
  rw [lt_div_iff₀ hs]
  refine (mul_le_mul_of_nonneg_left ha hA.le).trans_lt ?_
  rw [Real.rpow_add_one hh'.ne',mul_left_comm]
  exact mul_lt_of_lt_one_right (by positivity) h₂

def Sufficient (a b : ℝ) :=
  ∃ ε > (0:ℝ), ∃ R > (0:ℝ), ∀ {Φ : E 2 → ℝ} {W F : E 2 → E 2} {r t : ℝ},
    t ≠ 0 → R < r → Data Φ W F (base (radial b) (sign a t)) r ε →
    EndCriteria.Reduced Φ W false t r 0 0

end Corner.DilateField
