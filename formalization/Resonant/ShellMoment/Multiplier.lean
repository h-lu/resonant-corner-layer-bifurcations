module
public import Resonant.ShellMoment.Bound

@[expose] public noncomputable section
namespace Corner.ShellMoment
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {N n k l : ℕ} {v : Normal} {d : Data N} {R U : Family N}
  {a b c s r t h C M B : ℝ} {x : E N} {ψ f g : Field N}
open Counting

lemma poly_bound {F : Line} (hf : PolynomialGrowth F) :
    ∃ k : ℕ, ∃ B > 0, ∀ s, |F s| ≤ B * amp k s := by
  obtain ⟨B,hB,k,hk⟩ := hf
  refine ⟨k,B*2^k,by positivity,fun s => ?_⟩
  rw [amp,mul_assoc,← mul_pow]
  have he : 1 + |s| ≤ 2*(1+s^2) := by
    nlinarith [sq_nonneg (|s|-1),_root_.sq_abs s]
  exact (hk s).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he _) hB.le)

lemma scaled_bound (hd : Geometry d) (hf : ContinuousOn f d.closed)
    (hp : ContinuousOn ψ d.closed) (hb : ∀ x ∈ d.closed, |f x| ≤ B * probe d h k x) :
    (∫ x in d.Ω, (f x * ψ x)^2) ≤ B^2 * (∫ x in d.Ω, (probe d h k x * ψ x)^2) := by
  have hc : ContinuousOn (probe d h k) d.closed :=
    fun _ hx => (probe_reg hd h k _ hx).continuousAt.continuousWithinAt
  rw [← integral_const_mul]
  refine setIntegral_mono_on (int hd ((hf.mul hp).pow 2))
    ((int hd ((hc.mul hp).pow 2)).const_mul _) hd.isOpen.measurableSet (fun x hx => ?_)
  rw [mul_pow,mul_pow,← mul_assoc,← mul_pow B,← _root_.sq_abs (f x)]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) (hb x (subset_closure hx)) 2) (sq_nonneg _)

lemma polynomial (hd : Geometry d) (hs : SmoothN d U) (hw : Weights d U)
    {F : Line} (hf : PolynomialGrowth F) :
    ∃ M > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ a ψ, Mode d h (U h) a ψ → a ≤ 1 →
      ∀ f : Field N, ContinuousOn f d.closed → (∀ x ∈ d.closed, |f x| ≤ |F (stretch d h x)|) →
        (∫ x in d.Ω, (f x * ψ x)^2) ≤ M := by
  obtain ⟨k,B,hB,hb⟩ := poly_bound hf
  obtain ⟨M,hM,he⟩ := uniform hd hs hw k
  refine ⟨B^2*M,by positivity,?_⟩
  filter_upwards [he] with h hh a ψ hm ha f hc hf'
  exact (scaled_bound hd hc (cont hm.1) (k := k) (h := h)
    (fun x hx => (hf' x hx).trans (hb _))).trans
      (mul_le_mul_of_nonneg_left (hh a ψ hm ha) (sq_nonneg _))

end Corner.ShellMoment
