module
public import Resonant.Cluster.Weight
@[expose] public noncomputable section
namespace Corner.Cluster
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Nonlinear Folds Reduce
variable {N k n m : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u v w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k}
variable {β : Weight B}

lemma weight_scalar (d : Data N) (φ : Field N) (c : Line) (h a : ℝ) (f g : Field N) :
    weighted d φ c h (a • f) (a • g) = c h * a^2 * weighted d φ 1 h f g := by
  unfold weighted
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Pi.smul_apply,smul_eq_mul,Pi.one_apply,div_eq_mul_inv]
  ring

lemma weight_eq (d : Data N) (φ : Field N) (c : Line) (h : ℝ) (f g : Field N) :
    weighted d φ c h f g = c h * weighted d φ 1 h f g := by
  simpa using weight_scalar d φ c h 1 f g

lemma scalar_mode {d : Data N} {b : Field N} {c₀ : Line}
    (hm : WMode d U b c h μ f) (ha : c₀ h * a^2 = c h) :
    WMode d U b c₀ h μ (a • f) := by
  refine ⟨smul_field hm.1 a,?_,fun x hx => ?_⟩
  · rw [weight_scalar,ha,← weight_eq]
    exact hm.2.1
  have he : Lap (a • f) x = a * Lap f x :=
    InnerProductSpace.laplacian_smul a (hm.1.1 x (subset_closure hx))
  have ht := hm.2.2 x hx
  rw [Tphys,P,Lin] at ht
  rw [Tphys,P,Lin,he,Pi.smul_apply,smul_eq_mul]
  linear_combination a * ht

lemma count_scale {d : Data N} {b : Field N} (hc : 0 < c h) :
    WCount d U b c h I n ↔ WCount d U b 1 h I n := by
  have ht : ∀ a : Line, ∀ k, (∃ l : Fin k → ℝ, ∃ e : Fin k → Field N,
      (∀ i, l i ∈ I ∧ WMode d U b a h (l i) (e i)) ∧
      ∀ i j, i ≠ j → weighted d b a h (e i) (e j) = 0) →
      ∀ (a' : Line) r, a' h * r^2 = a h → ∃ l : Fin k → ℝ, ∃ e : Fin k → Field N,
        (∀ i, l i ∈ I ∧ WMode d U b a' h (l i) (e i)) ∧
        ∀ i j, i ≠ j → weighted d b a' h (e i) (e j) = 0 := by
    rintro a k ⟨l,e,he,ho⟩ a' r hr
    refine ⟨l,fun i => r • e i,fun i => ⟨(he i).1,scalar_mode (he i).2 hr⟩,?_⟩
    intro i j hij
    rw [weight_scalar,hr,← weight_eq]
    exact ho i j hij
  unfold WCount
  suffices he : ({k | ∃ l : Fin k → ℝ, ∃ e : Fin k → Field N,
      (∀ i, l i ∈ I ∧ WMode d U b c h (l i) (e i)) ∧
      ∀ i j, i ≠ j → weighted d b c h (e i) (e j) = 0} : Set ℕ) =
      {k | ∃ l : Fin k → ℝ, ∃ e : Fin k → Field N,
      (∀ i, l i ∈ I ∧ WMode d U b 1 h (l i) (e i)) ∧
      ∀ i j, i ≠ j → weighted d b 1 h (e i) (e j) = 0} by rw [he]
  ext k
  exact ⟨fun e => ht c k e 1 (Real.sqrt (c h)) (by simp [Real.sq_sqrt hc.le]),
    fun e => ht 1 k e c (Real.sqrt (c h))⁻¹
      (by simp [inv_pow,Real.sq_sqrt hc.le,hc.ne'])⟩


end Corner.Cluster
