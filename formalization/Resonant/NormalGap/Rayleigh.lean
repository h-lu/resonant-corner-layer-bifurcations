module
public import Resonant.NormalODE.Perp

@[expose] public noncomputable section
namespace Corner.NormalGap
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 470000
variable {V f g w φ : Line} {v : Normal} {r s t a b c h q M L R δ ε γ : ℝ}
  {n : ℕ} {j : LineJet}
open Tangential.LineForm Energy

/-- Rayleigh inequality with a finite penalty in a distinguished direction.
The finite sections use orthogonality in the weighted graph as well as in L². -/
lemma penalized {B : Weight} {ι : Type*} (b : HilbertBasis ι ℝ H) {κ : ι → ℝ}
    {u : ι → graph B} (hj : ∀ i, J B (u i) = b i) (he : ∀ i, Eigen (u i) (κ i))
    (x : graph B) (P : H) {a C : ℝ}
    (ha : ∀ i, a * ⟪J B x,b i⟫ * ⟪b i,J B x⟫ -
      C * ⟪J B x,P⟫ * (⟪J B x,b i⟫ * ⟪b i,P⟫) ≤
        κ i * ⟪J B x,b i⟫ * ⟪b i,J B x⟫) :
    a * ⟪J B x,J B x⟫ - C * ⟪J B x,P⟫ ^ 2 ≤ ⟪x,x⟫ := by
  rw [sq,← mul_assoc]
  apply le_of_tendsto (((b.hasSum_inner_mul_inner (J B x) (J B x)).mul_left a).sub
    ((b.hasSum_inner_mul_inner (J B x) P).mul_left (C * ⟪J B x,P⟫)))
  apply Eventually.of_forall
  intro S
  let c := fun i => ⟪b i,J B x⟫
  have sm (i : ι) (y : graph B) : ⟪c i • u i,y⟫ = c i * ⟪u i,y⟫ :=
    real_inner_smul_left (u i) y (c i)
  let z := ∑ i ∈ S, c i • u i
  have hz (i : ι) (hi : i ∈ S) : ⟪b i,J B z⟫ = c i := by
    simp only [z,map_sum,map_smul,hj,inner_sum,real_inner_smul_right,
      orthonormal_iff_ite.mp b.orthonormal]
    simp [hi]
  have ho : ⟪z,x-z⟫ = 0 := by
    unfold z at *
    rw [sum_inner]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [sm i,he i,hj,map_sub,inner_sub_right,hz _ hi]
    simp [c]
  have hl : ⟪z,x⟫ ≤ ⟪x,x⟫ := by
    have hn := real_inner_self_nonneg (x := x-z)
    rw [inner_sub_left,ho,inner_sub_right,real_inner_comm z x] at hn
    linarith
  refine le_trans ?_ hl
  unfold z
  rw [sum_inner]
  apply Finset.sum_le_sum
  intro i _
  rw [sm i,he i,hj]
  dsimp only [c]
  have h₀ := ha i
  rw [real_inner_comm (J B x) (b i)] at h₀ ⊢
  linarith only [h₀]


end Corner.NormalGap
