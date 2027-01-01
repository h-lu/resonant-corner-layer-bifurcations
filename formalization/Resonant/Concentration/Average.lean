module
public import Resonant.Concentration.Kernel

@[expose] public noncomputable section
namespace Corner.Concentration
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
variable {n : ℕ} {z u w : E N} {a b M R K L t ε : ℝ} {S : Set (E N)}
    {f g φ : Field N} {U : Family N}

def sample (g : Field N) (h : ℝ) (y z : E N) := kernel z * g (y+h • z)

lemma total (hg : Integrable g) (hm : Measurable g) (hn : ∀ x, 0 ≤ g x) (h : ℝ) :
    Integrable (Function.uncurry (sample g h)) (volume.prod volume) ∧
      (∫ y, ∫ z, sample g h y z) = (∫ z : E N, kernel z) * (∫ y, g y) := by
  have ha : Measurable (Function.uncurry (sample g h)) :=
    (kernel_cont.measurable.comp measurable_snd).mul
      (hm.comp (show Continuous (fun p : E N × E N => p.1 + h • p.2) by fun_prop).measurable)
  have hi : Integrable (Function.uncurry (sample g h)) (volume.prod volume) := by
    refine (integrable_prod_iff' ha.aestronglyMeasurable).mpr
      ⟨Eventually.of_forall (fun z => (hg.comp_add_right (h • z)).const_mul (kernel z)),?_⟩
    refine ((kernel_int N).mul_const (∫ x, g x)).congr (Eventually.of_forall fun z => ?_)
    have he (x : E N) : ‖sample g h x z‖ = kernel z * g (x+h • z) :=
      Real.norm_of_nonneg (mul_nonneg (kernel_pos _).le (hn _))
    simp only [Function.uncurry,he,integral_const_mul,integral_add_right_eq_self]
  refine ⟨hi,?_⟩
  rw [integral_integral_swap hi]
  simp only [sample,integral_const_mul,integral_add_right_eq_self,integral_mul_const]

lemma select (hg : Integrable g) (hm : Measurable g) (hn : ∀ x, 0 ≤ g x)
    (hS : MeasurableSet S) (hi : IntegrableOn (fun y => φ y ^ 2) S)
    (hp : 1/2 ≤ ∫ y in S, φ y^2) (h : ℝ) (hε : 0 < ε)
    (he : (∫ z : E N, kernel z) * (∫ y, g y) < ε/2) :
    ∃ y ∈ S, φ y ≠ 0 ∧ Integrable (sample g h y) ∧
      (∫ z, sample g h y z) ≤ ε * φ y^2 := by
  obtain ⟨hf,ht⟩ := total hg hm hn h
  have hj : Integrable (fun y => ∫ z, sample g h y z) := hf.integral_prod_left
  have hv (y) : 0 ≤ ∫ z, sample g h y z :=
    integral_nonneg fun z => mul_nonneg (kernel_pos _).le (hn _)
  by_contra! hbad
  have hl : (∫ y in S, ε * φ y^2) ≤ ∫ y in S, ∫ z, sample g h y z := by
    apply integral_mono_ae (hi.const_mul ε) hj.integrableOn
    filter_upwards [ae_restrict_mem hS,ae_restrict_of_ae hf.prod_right_ae] with y hy ht'
    by_cases hz : φ y = 0
    · simpa [hz] using hv y
    exact (hbad y hy hz ht').le
  rw [integral_const_mul] at hl
  have hk := (mul_le_mul_of_nonneg_left hp hε.le).trans
    (hl.trans (setIntegral_le_integral hj (Eventually.of_forall hv)))
  rw [ht] at hk
  linarith

end Corner.Concentration
