module
public import Resonant.Concentration.Average

@[expose] public noncomputable section
namespace Corner.Concentration
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
variable {n : ℕ} {z u w : E N} {a b M R K L t ε : ℝ} {S : Set (E N)}
    {f g φ : Field N} {U : Family N}

lemma kernel_shift (z u : E N) :
    kernel z ≤ (cost N 1 * price u)^2 * kernel (u+z) := by
  unfold kernel
  rw [← div_eq_mul_inv,le_div_iff₀ (pow_pos (price_pos _) _),inv_mul_le_iff₀
    (pow_pos (price_pos _) _),mul_comm,← mul_pow]
  exact pow_le_pow_left₀ (price_pos _).le (price_add ..) _

def Quiet (g φ : Field N) (h ε : ℝ) (x : E N) :=
  Integrable (sample g h x) ∧ (∫ z, sample g h x z) ≤ ε * φ x^2

lemma Quiet.move (hq : Quiet g φ h ε y) (hn : ∀ x, 0 ≤ g x) (hm : Measurable g)
    (hh : 0 < h) (hε : 0 < ε) (hb : price (offset h y x) * |φ y| ≤ L * |φ x|) :
    Quiet g φ h ((cost N 1 * L)^2 * ε) x := by
  let u := offset h y x
  let M := (cost N 1 * price u)^2
  have ht (z : E N) : sample g h x z ≤ M * sample g h y (u+z) := by
    unfold sample
    rw [translate hh,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (kernel_shift z u) (hn _)
  have hi := (hq.1.comp_add_left u).const_mul M
  have hs : Integrable (sample g h x) := by
    have hk : Measurable (sample g h x) := kernel_cont.measurable.mul
      (hm.comp (show Continuous (fun z : E N => x+h • z) by fun_prop).measurable)
    exact hi.mono' hk.aestronglyMeasurable (Eventually.of_forall fun z =>
      (Real.norm_of_nonneg (mul_nonneg (kernel_pos z).le (hn _))).le.trans (ht z))
  refine ⟨hs,(integral_mono hs hi ht).trans ?_⟩
  rw [integral_const_mul,integral_add_left_eq_self]
  refine (mul_le_mul_of_nonneg_left hq.2 (sq_nonneg _)).trans ?_
  have hb' := pow_le_pow_left₀ (mul_nonneg (price_pos _).le (abs_nonneg _)) hb 2
  rw [mul_pow,mul_pow,sq_abs,sq_abs] at hb'
  unfold u
  linarith only [mul_le_mul_of_nonneg_left hb' (show 0 ≤ (cost N 1)^2*ε by positivity)]

lemma Quiet.integral (hq : Quiet g φ h ε x) (hn : ∀ x, 0 ≤ g x)
    (hk : IsCompact S) (hb : ∀ z ∈ S, ‖z‖ ≤ R)
    (hl : ∀ z ∈ S, a*φ x^2 ≤ g (x+h • z)) :
    volume.real S * (a * φ x^2) ≤ (cost N R)^2 * (ε*φ x^2) := by
  have hc : IntegrableOn (fun _ => a * φ x^2) S volume := integrableOn_const hk.measure_lt_top.ne
  have ht := (hq.1.const_mul (cost N R ^ 2))
  have he : (∫ _z in S, a * φ x^2) ≤ ∫ z in S, cost N R^2 * sample g h x z := by
    apply setIntegral_mono_on hc ht.integrableOn hk.measurableSet
    intro z hz
    apply (hl _ hz).trans
    rw [sample,← mul_assoc]
    refine le_mul_of_one_le_left (hn _) ?_
    rw [kernel,← div_eq_mul_inv,le_div_iff₀ (pow_pos (price_pos _) _),one_mul]
    exact pow_le_pow_left₀ (price_pos _).le (price_le (hb _ hz)) 2
  have hu := he.trans (setIntegral_le_integral ht (Eventually.of_forall fun z =>
    mul_nonneg (sq_nonneg _) (mul_nonneg (kernel_pos _).le (hn _))))
  rw [setIntegral_const,smul_eq_mul,integral_const_mul] at hu
  exact hu.trans (mul_le_mul_of_nonneg_left hq.2 (sq_nonneg _))

end Corner.Concentration
