module
public import Resonant.GroundBand.Eigen

@[expose] public noncomputable section
namespace Corner.GroundBand
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip Rayleigh Rungs
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ γ η d A D B : ℝ} {S : Scale} {i j : Axis} {l k m n N : ℕ}
  {q p : Meridian.Index} {σ : Bool} {u w y f g : graph S.A} {T U : Op S}
  {W : Submodule ℂ (graph S.A)} {P : Problem S}

def factor (C η : ℝ) := C^2 / η / η

lemma factor_pos (hC : 0 < C) (hη : 0 < η) : 0 < factor C η := by
  unfold factor
  positivity

lemma Split.tail_bound (H : Split S M h γ f w) (E : ModeAt v S M h γ C a n m (f+w)) :
    Rungs.weight M h w ≤ factor C (margin S γ) * h^2 * Rungs.weight M h f := by
  have hp := margin_pos E.ground
  have hv : 0 ≤ Rayleigh.mass w := sq_nonneg _
  have h₀ := H.reserve E.ground
  have h₁ := (abs_le.mp (E.small.diag w)).1
  have h₂ := mul_le_mul_of_nonneg_right (abs_le.mp E.level).2 hv
  have h₃ := H.2.2
  have h₄ := E.eqn.test H
  have h₅ := E.sharp.young hp H.1 w
  have h₆ := neg_le_abs (cross (patch S M h) w f)
  apply le_of_mul_le_mul_left _ hp
  rw [← mul_assoc,← mul_assoc,GroundBand.factor,mul_div_cancel₀ _ hp.ne']
  linarith only [h₀,h₁,h₂,h₃,h₄,h₅,h₆,mul_nonneg hp.le (weight_nn M h w),
    mul_nonneg (sq_nonneg (h*m)) hv]

def penalty (C D η : ℝ) := loss D η + (D+η)*factor C η

lemma penalty_pos (hc : 0 < C) (hd : 0 < D) (he : 0 < η) : 0 < penalty C D η :=
  add_pos (loss_pos hd he) (mul_pos (add_pos hd he) (factor_pos hc he))

def formError (S : Scale) (γ C D : ℝ) := penalty C D (margin S γ) * (2*Rungs.radius S γ)

namespace ModeAt
variable (H : ModeAt v S M h γ C a n m u)
include H

lemma pieces :
    ∃ f w, u = f+w ∧ Split S M h γ f w ∧
    Rungs.weight M h f ≤ 2 * Rungs.radius S γ * Rayleigh.mass u ∧
    Rungs.weight M h w ≤ factor C (margin S γ) * h^2 * Rungs.weight M h f := by
  obtain ⟨f,w,rfl,he⟩ := GroundBand.split H.ground H.valid u
  refine ⟨f,w,rfl,he,?_,he.tail_bound H⟩
  exact le_trans ((le_add_of_nonneg_right (weight_nn M h w)).trans_eq he.weight_add.symm) H.size

lemma small_form (ht : Compressed M h T D) :
    |energy T u| ≤ formError S γ C D * h^2 * Rayleigh.mass u := by
  obtain ⟨f,w,rfl,he,hf,hw⟩ := H.pieces
  have hη := margin_pos H.ground
  refine (ht.bound hη he.1 w (ht.general w)).trans ?_
  apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hw (add_pos ht.pos hη).le))
  have hp := penalty_pos H.sharp.pos ht.pos hη
  have hb := mul_le_mul_of_nonneg_left hf (mul_nonneg hp.le (sq_nonneg h))
  unfold formError
  unfold penalty at hb ⊢
  linarith only [hb]
end ModeAt

end Corner.GroundBand
