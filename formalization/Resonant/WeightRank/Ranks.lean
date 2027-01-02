module
public import Resonant.WeightRank.Sandwich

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

def count (A : SurfaceSpec.Expansion s) (h : ℝ) : ℕ :=
  (A.val ⁻¹' Iic (1/h^2)).ncard

lemma squeeze (A : SurfaceSpec.Expansion s) (S : SurfaceSpec.Expansion q)
    (hh : 0 < h) (hl : 0 < L) (hm : 0 < M)
    (h₁ : ∀ y ∈ B.D, L^2 * ρ y ≤ -V y - b)
    (h₂ : ∀ y ∈ B.D, -V y + b ≤ M^2 * ρ y) :
    count A (h/L) ≤ (S.val ⁻¹' Iic (-b)).ncard ∧
    (S.val ⁻¹' Iic b).ncard ≤ count A (h/M) := by
  have he := form_bounds s q h₁ h₂
  constructor
  · refine Set.ncard_le_ncard ?_ (S.finite bddAbove_Iic)
    intro k hk
    change S.val k ≤ -b
    change A.val k ≤ 1/(h/L)^2 at hk
    obtain ⟨F,hF,hA⟩ := (A.minmax k).1
    refine (S.minmax k).2 ⟨F,hF,fun ξ hξ => ?_⟩
    have hf := (hA ξ hξ).trans (mul_le_mul_of_nonneg_right hk (sq_nonneg _))
    have eq : h ^ 2 * (1 / (h / L) ^ 2 * ‖s.K ξ‖ ^ 2) = L^2 * ‖s.K ξ‖^2 := by field_simp
    linarith only [(he ξ).1,eq,mul_le_mul_of_nonneg_left hf (sq_nonneg h)]
  refine Set.ncard_le_ncard ?_ (A.finite bddAbove_Iic)
  intro k hk
  change A.val k ≤ 1/(h/M)^2
  change S.val k ≤ b at hk
  obtain ⟨F,hF,hS⟩ := (S.minmax k).1
  refine (A.minmax k).2 ⟨F,hF,fun ξ hξ => ?_⟩
  have hf := (hS ξ hξ).trans (mul_le_mul_of_nonneg_right hk (sq_nonneg _))
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hh)
  rw [show h ^ 2 * (1 / (h / M) ^ 2 * ‖s.K ξ‖ ^ 2) = M^2 * ‖s.K ξ‖^2 by field_simp]
  linarith only [(he ξ).2,hf]

end Corner.WeightRank
