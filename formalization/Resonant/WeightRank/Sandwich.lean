module
public import Resonant.CompareLevel.Model

@[expose] public noncomputable section
namespace Corner.WeightRank
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 470000
open Physical Outside
open SliceForm (tang tang_inner symmetry perp)
open Virial (divergence)
open Compression (window short)
variable {N n : ℕ} {d : Data N} {x y z e w : E N} {D : Set (E N)} {T : Collar d}
  {f g u p q V : Field N} {X Y : E N → E N} {χ η : Line} {v : Normal} {W : Coeff N}
  {r t a b c h C ε δ : ℝ} {i j m : ℕ}
open Surface (C2 Sheet grad energy form op)
variable {B : Sheet N} {ρ : Field N} {ξ ζ : B.space} {l ℓ : ℝ}
open SurfaceSpec (DataSet bounded)
open SurfaceSpec (μ)
variable {s : DataSet B 1 0 ρ} {q : DataSet B (h^2) V 1} {L M : ℝ} {U : Family N}

lemma int_pair (B : Sheet N) (ξ : B.space) (hf : ContinuousOn f B.D) :
    Integrable (fun x => (f * ⇑(B.J ξ)) x * (B.J ξ) x) (μ B) := by
  have hg : MemLp (⇑(B.J ξ)) 2 (μ B) := Lp.memLp _
  exact (show MemLp (f * ⇑(B.J ξ)) 2 (μ B) from (bounded B hf).mul hg).integrable_mul hg

lemma form_bounds (s : DataSet B 1 0 ρ) (q : DataSet B (h^2) V 1)
    (hl : ∀ y ∈ B.D, L * ρ y ≤ -V y - b)
    (hu : ∀ y ∈ B.D, -V y + b ≤ M * ρ y) (ξ : B.space) :
    q.Q ξ ξ + b*‖q.K ξ‖^2 ≤ h^2*s.Q ξ ξ - L*‖s.K ξ‖^2 ∧
    h^2*s.Q ξ ξ - M*‖s.K ξ‖^2 ≤ q.Q ξ ξ - b*‖q.K ξ‖^2 := by
  let f := ⇑(B.J ξ)
  have hf : MemLp f 2 (μ B) := Lp.memLp _
  have hv := int_pair B ξ q.hV
  have hw := int_pair B ξ s.hw
  have hi : Integrable (fun x => f x * f x) (μ B) := hf.integrable_mul hf
  have hz : s.Q ξ ξ = ⟪B.G ξ,B.G ξ⟫ := by
    rw [s.apply,s.potential (ξ := ξ) (ζ := ξ) EventuallyEq.rfl EventuallyEq.rfl]
    simp [surfacePair]
  rw [hz,q.apply,q.potential (ξ := ξ) (ζ := ξ) EventuallyEq.rfl EventuallyEq.rfl,
    ← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,q.plain,
    s.mass (ξ := ξ) (ζ := ξ) EventuallyEq.rfl EventuallyEq.rfl]
  have he : surfacePair B.D (V*f) f + b*surfacePair B.D f f ≤
      (-L)*surfacePair B.D (ρ*f) f := by
    unfold surfacePair
    rw [← integral_const_mul,← integral_const_mul,← integral_add hv (hi.const_mul _)]
    refine integral_mono_ae (hv.add (hi.const_mul _)) (hw.const_mul _) ?_
    filter_upwards [ae_restrict_mem B.measurable] with x hx
    simp only [Pi.mul_apply]
    linarith only [mul_le_mul_of_nonneg_right (hl x hx) (sq_nonneg (f x))]
  have he' : (-M)*surfacePair B.D (ρ*f) f ≤
      surfacePair B.D (V*f) f - b*surfacePair B.D f f := by
    unfold surfacePair
    rw [← integral_const_mul,← integral_const_mul,← integral_sub hv (hi.const_mul _)]
    refine integral_mono_ae (hw.const_mul _) (hv.sub (hi.const_mul _)) ?_
    filter_upwards [ae_restrict_mem B.measurable] with x hx
    simp only [Pi.mul_apply]
    linarith only [mul_le_mul_of_nonneg_right (hu x hx) (sq_nonneg (f x))]
  unfold f at he he'
  constructor <;> linarith only [he,he']

end Corner.WeightRank
