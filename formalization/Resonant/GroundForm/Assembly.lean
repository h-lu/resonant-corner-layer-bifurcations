module
public import Resonant.GroundForm.System

@[expose] public noncomputable section
namespace Corner.GroundForm
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip Rayleigh Rungs
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ γ η d A D B : ℝ} {S : Scale} {i j : Axis} {l k m n N : ℕ}
  {q p : Meridian.Index} {σ : Bool} {u w y f g : graph S.A} {T U : Op S}
  {W : Submodule ℂ (graph S.A)} {P : Problem S}
open GroundBand
variable {F G : Strip.Field} {d₁ d₂ : ℝ → ℂ} {U V : Line} {p₀ : Plane} {y₁ y₂ : Meridian.H}

namespace Estimates
variable {Q : Array3} (H : Estimates h C k Q)
include H

lemma ground_form (hv : Calibrated v) (G : Ground v S γ)
    (hm : ModelSmooth M) (hh : 0 ≤ h) (hD : Rungs.constant M ≤ D)
    (hf : f ∈ GroundBand.first S) :
    |energy (assemble S Q) f| ≤ total S C D k * h^2 * Rungs.weight M h f := by
  have he (i j : Axis) := compression hv G hm hh H.pos.le hD (H.slab i j) (H.second i j) hf
  simp only [energy,assemble,sum_apply,inner_sum,Complex.re_sum]
  exact (sum_real he).trans_eq (by unfold total; ring)

lemma cross_form (hm : ModelSmooth M) (hh : 0 ≤ h) (hD : Rungs.constant M ≤ D)
    (hf : f ∈ GroundBand.first S) (w : graph S.A) :
    |cross (assemble S Q) w f| ≤ total S C D k * h *
      Real.sqrt (Rungs.weight M h f) * Real.sqrt (Rungs.weight M h w) := by
  rw [GroundBand.cross]
  apply le_trans (Complex.abs_re_le_norm _)
  simp only [assemble,sum_apply,inner_sum]
  have he (i j : Axis) := mixed hm hh (mul_nonneg H.pos.le hh) hD
    (H.slab i j).good (H.first i j) hf w
  exact (FlatForm.sum_axes he).trans_eq (by unfold total; ring)

theorem compressed (hv : Calibrated v) (G : Ground v S γ)
    (hm : ModelSmooth M) (hh : 0 ≤ h) (hD : Rungs.constant M ≤ D)
    (hb : bound C D h k ≤ total S C D k) :
    Compressed M h (assemble S Q) (total S C D k) := by
  refine ⟨total_pos S H.pos ((constant_pos hm).trans_le hD) k,H.symmetric S,
    fun u => ?_,fun _ => H.ground_form hv G hm hh hD,fun _ => H.cross_form hm hh hD⟩
  have he := H.operator_bound hm hh hD u u
  rw [mul_assoc,Real.mul_self_sqrt (weight_nn ..)] at he
  exact (Complex.abs_re_le_norm _).trans (he.trans
    (mul_le_mul_of_nonneg_right hb (weight_nn ..)))

end Estimates

lemma relative_patch (hm : ModelSmooth M) (hh : 0 ≤ h) (hD : Rungs.constant M ≤ D)
    (H : Estimates h C k (Strip.correction S M h)) (hη : 0 ≤ η) (hb : bound C D h k ≤ η) :
    Rungs.Relative S M h η := by
  refine ⟨hη,fun u w => (H.operator_bound hm hh hD u w).trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

end Corner.GroundForm
