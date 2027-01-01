module
public import Resonant.DilateField.Data

@[expose] public noncomputable section
namespace Corner.DilateField
open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
open MovingJet RadialJet BlockSpeed
variable {k n m j l : ℕ} {x y u w : E k} {Φ Ψ : E k → ℝ} {F G Q : E k → E k}
    {a b c d s t r A B C H ε δ η ρ p : ℝ} {J K : E k →L[ℝ] E k} {tor : Bool}

lemma linear_scale (hs : 0 < s) (a : ℝ) :
    (s^2)⁻¹ • scalar k (a*s^2) = scalar k a := by
  rw [scalar,scalar,smul_smul,show (s^2)⁻¹*(a*s^2) = a by field_simp]

lemma approximation (hs : 0 < s)
    (hF : ∀ x, ‖x‖ ≤ r → ContDiffAt ℝ ∞ F x)
    (hQ : ContDiff ℝ ∞ Q) (hq : Q 0 = 0)
    (hd : ∀ x, fderiv ℝ Q (s • x) = s^2 • fderiv ℝ Q x)
    (hf : ‖F 0‖ ≤ ε*s^3)
    (he : ∀ z, ‖z‖ ≤ r →
      ‖fderiv ℝ F z - (scalar k (a*s^2) + fderiv ℝ Q z)‖ ≤ ε*(s^2 + ‖z‖^2)) :
    Comparison (stretch s F) (base Q a) (r/s) ε := by
  refine ⟨fun x hx => ?_,(scalar k a).contDiff.add hQ,?_,fun x hx => ?_⟩
  · exact (contDiffAt_const (c := (s^3)⁻¹)).smul ((hF _ ((mem hs).mpr hx)).comp x
      (scalar k s).contDiff.contDiffAt)
  · rw [base,stretch,smul_zero,smul_zero,hq,add_zero,sub_zero,norm_smul,
      Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ (by positivity),mul_comm]
    exact hf
  · have hz := (mem hs).mpr hx
    have ha : fderiv ℝ (base Q a) x =
        (s^2)⁻¹ • (scalar k (a*s^2) + fderiv ℝ Q (s • x)) := by
      rw [fderiv_base a hQ x,hd,smul_add,linear_scale hs,inv_smul_smul₀ (by positivity)]
    erw [df_stretch hs (hF _ hz),ha,← smul_sub,norm_smul,
      Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ (by positivity)]
    refine (he _ hz).trans (le_of_eq ?_)
    rw [norm_smul,Real.norm_of_nonneg hs.le,mul_pow]
    ring

def sign (a t : ℝ) := if t < 0 then -a else a

lemma sign_time (a t : ℝ) : sign a t * |t| = a*t := by
  unfold sign
  split
  · rw [abs_of_neg (by assumption),neg_mul_neg]
  · rw [abs_of_nonneg (by linarith)]

theorem planar (h : MovingJet.Slice Φ F (radial b) (a*t) t r ε) :
    Data (pull (Real.sqrt |t|) Φ) (actual (Real.sqrt |t|) F) (stretch (Real.sqrt |t|) F)
      (base (radial b) (sign a t)) (r / Real.sqrt |t|) ε := by
  have hs := Real.sqrt_pos.mpr (abs_pos.mpr h.nonzero)
  refine scaled hs h.potential (approximation hs h.potential.field (smooth_radial b)
    (by simp [radial]) (deriv_scale b _) ?_ ?_)
  · rw [pow_succ,Real.sq_sqrt (abs_nonneg _),← mul_assoc]
    exact h.base
  · rw [Real.sq_sqrt (abs_nonneg _),sign_time]
    exact h.derivative

end Corner.DilateField
