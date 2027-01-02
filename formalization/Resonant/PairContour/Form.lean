module
public import Resonant.ShapeCount.Ready
public import Resonant.Variation.Cauchy

@[expose] public noncomputable section
namespace Corner.PairContour
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 500000
variable {S : Scale} {P Q : Problem S} {R : Resolution P}
  {u w y f g : graph S.A} {A B T : Op S} {k i j n m : ℕ}
  {a b c h s t C K r δ ρ ε γ : ℝ} {M : Cylinder} {v : Normal} {L : Levels}
  {p q : Strip.Plane} {l : ℤ} {σ : Bool} {z ξ : ℂ} {e : Meridian.H}

def form (T : Op S) (z : ℂ) := T - z • Meridian.base S

lemma form_pair (T : Op S) (z : ℂ) (u w : graph S.A) :
    ⟪w,form T z u⟫_ℂ = ⟪w,T u⟫_ℂ - z * ⟪J S.A w,J S.A u⟫_ℂ := by
  change ⟪w,T u - z • dual S (J S.A u)⟫_ℂ = _
  rw [inner_sub_right,inner_scale_right,dual_pair]

lemma left (R : Resolution P) (i : ℕ) (z : ℂ) (u : graph S.A) :
    ⟪R.vec i,form P.T z u⟫_ℂ = (↑(R.val i) - z) * ⟪R.basis i,J S.A u⟫_ℂ := by
  rw [form_pair,Rayleigh.eigen_left (R.eig i),R.image,sub_mul]

lemma eq (R : Resolution P) (h : ∀ i, ⟪R.basis i,J S.A u⟫_ℂ = ⟪R.basis i,J S.A w⟫_ℂ) :
    u = w := by
  apply J_injective S.L S.A
  apply R.basis.repr.injective
  exact lp.ext (funext fun i => by rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,h])

lemma injective (R : Resolution P) (h : ∀ i, (R.val i:ℂ) ≠ z) :
    Function.Injective (form P.T z) := by
  intro u w he
  apply eq R
  intro i
  exact mul_left_cancel₀ (sub_ne_zero.mpr (h i)) (by rw [← left,← left,he])

lemma index (P : Problem S) (z : ℂ) :
    (form P.T z).IsFredholm ∧ (form P.T z).index = 0 := by
  have hc : IsCompactOperator (((-z - (P.shift:ℂ)) • Meridian.base S : Op S)) :=
    ((Meridian.compact S).clm_comp (dual S)).smul (-z - (P.shift:ℂ))
  have he : form P.T z = P.R + (-z - (P.shift:ℂ)) • Meridian.base S := by
    apply ContinuousLinearMap.ext
    intro u
    change P.T u - z • Meridian.base S u =
      P.T u + (P.shift:ℂ) • Meridian.base S u + (-z - (P.shift:ℂ)) • Meridian.base S u
    rw [sub_smul,neg_smul]
    abel
  have hi : P.R.index = 0 := by
    rw [ContinuousLinearMap.index_def]
    exact LinearMap.index_of_bijective P.invertible.bijective
  rw [he]
  exact ⟨P.invertible.isFredholm.add_of_isCompactOperator hc,
    (ContinuousLinearMap.index_add_of_isCompactOperator P.invertible.isFredholm hc).trans hi⟩

theorem inverse (R : Resolution P) (h : ∀ i, (R.val i:ℂ) ≠ z) :
    (form P.T z).IsInvertible := by
  obtain ⟨hf,hi⟩ := index P z
  have := hf.finite_coker
  exact ContinuousLinearMap.isInvertible_iff_isFredholm_and_bijective.mpr
    ⟨hf,(form P.T z).bijective_of_injective_of_index_eq_zero (injective R h) hi⟩

end Corner.PairContour
