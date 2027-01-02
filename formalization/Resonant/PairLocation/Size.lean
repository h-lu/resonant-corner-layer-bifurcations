module
public import Resonant.PairRegime.Criterion

@[expose] public noncomputable section
namespace Corner.PairLocation
open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
open MovingJet RadialJet BlockSpeed
variable {k n m j l : ℕ} {x y u w : E k} {Φ Ψ : E k → ℝ} {F G Q : E k → E k}
    {a b c d s t r A B C H ε δ η ρ p : ℝ} {J K : E k →L[ℝ] E k} {tor : Bool}
open Away Isolate
variable {ι κ : Type} {R : Regime ι} {S : Regime κ} {f g q : ι → ℝ}
  {v₀ : ι → E k} {b₀ : Bool} {i₀ : κ → ι}
open SlowScale PairRegime
variable {u : ι → Item} {z : Item}
variable {ξ η : E 4} {X Y : ι → E 4} {v : Item}

def gap (z : Item) := min z.B |z.B+z.C|

lemma gap_pos (h : z.Valid) : 0 < gap z := lt_min h.first (abs_pos.mpr h.plus)

lemma reciprocal (h : PairRegime.Family R u) : Slow R (fun i => (gap (u i))⁻¹) := by
  apply (h.Bi.abs.add h.plus.abs).mono
  filter_upwards with i
  unfold gap
  rcases le_total (u i).B |(u i).B+(u i).C| with he|he
  · rw [min_eq_left he]
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans (le_abs_self _)
  rw [min_eq_right he,← abs_inv,abs_abs]
  exact (le_add_of_nonneg_left (abs_nonneg _)).trans (le_abs_self _)

lemma scalar_size {x : ℝ} (hx : 0 ≤ x) (ha : 0 < a) (hb : 0 < b)
    (he : 0 ≤ ε) (hε : ε ≤ b/8)
    (hm : b/4*x^3 ≤ ε+ε*(1+x^2)*x + a*x) :
    x ≤ 1 + 8*(a+2*ε)*b⁻¹ := by
  rcases le_total x 1 with h|h
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  have hc : b/8*x^3 ≤ (a+2*ε)*x := by
    linarith [mul_le_mul_of_nonneg_left h he,mul_le_mul_of_nonneg_right hε
      (show 0 ≤ x^3 by positivity)]
  have hd : b/8*x^2 ≤ a+2*ε := by
    apply le_of_mul_le_mul_right _ (lt_of_lt_of_le zero_lt_one h)
    linarith
  apply le_trans _ (le_add_of_nonneg_left zero_le_one)
  rw [← div_eq_mul_inv,le_div_iff₀ hb]
  nlinarith [mul_le_mul_of_nonneg_right (show x ≤ x^2 by nlinarith) hb.le]

lemma size (h : z.Valid) (hε : z.ε ≤ gap z/8)
    (hx : ξ ∈ EndCriteria.roots z.W z.r) :
    ‖ξ‖ ≤ 1 + 8*(z.a+2*z.ε)*(gap z)⁻¹ := by
  have he := h.data.value hx.1
  rw [(NearZero.eq_zero h.data ξ).mp hx.2,zero_sub,norm_neg] at he
  have hf := norm_sub_le (z.model ξ) (z.speed • ξ)
  rw [norm_smul,Real.norm_eq_abs,h.speed_abs] at hf
  have hg : z.model ξ - z.speed • ξ = z.field ξ := by
    rw [Item.model,DilateField.base,add_sub_cancel_left]
  rw [hg] at hf
  exact scalar_size (norm_nonneg _) h.pos (gap_pos h) h.data.nonneg hε
    ((PairCubic.lower z.D (gap_pos h) (min_le_left ..) (min_le_right ..) ξ).trans
      (hf.trans (by gcongr)))

end Corner.PairLocation
