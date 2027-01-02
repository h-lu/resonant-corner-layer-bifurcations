module
public import Resonant.Ripple.Plane
public import Resonant.Motion.Rates

@[expose] public noncomputable section
namespace Corner.Doublet
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {P Q : Problem S} {R : Resolution P} {D : Resolution Q}
  {u w y : graph S.A} {A B T : Op S} {k i j n m : ℕ}
  {a b c h s t C K r δ ρ ε : ℝ} {M : Cylinder} {v : Normal} {L : Levels}
open Strip Rayleigh
variable {q p : Meridian.Index} {l : ℤ} {σ : Bool} {f g : Wave}
  {δ₀ γ η d z x : ℝ} {W : Submodule ℂ (graph S.A)}
open Rungs
variable {f₀ : ℕ → ℝ} {e g₀ B₀ p₀ τ D₀ : ℝ}
open Passage
variable {α β α' β' : ℂ} {I : Finset ℕ} {c₀ : ℕ → ℂ}

open Duo
variable {b₁ b₂ : ℝ} {u₁ u₂ : graph S.A} {X : ℂ × ℂ}


def mix (u w : graph S.A) (X : ℂ × ℂ) := X.1 • u + X.2 • w

lemma mass_scale (α : ℂ) (u : graph S.A) :
    Rayleigh.mass (α • u) = ‖α‖^2 * Rayleigh.mass u := by
  rw [Rayleigh.mass,Rayleigh.mass,map_smul,norm_smul,mul_pow]

lemma one_side (H : Independent u w b) (hα : ‖β‖ ≤ ‖α‖) :
    ‖α‖^2 * (b/2) ≤ Rayleigh.mass (α • u + β • w) := by
  by_cases hh : α = 0
  · simp only [hh,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_mul]
    exact sq_nonneg _
  have he : ‖β/α‖ ≤ 1 := by rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr hh),one_mul]; exact hα
  have hg := mul_le_mul_of_nonneg_left (H.bound he) (sq_nonneg ‖α‖)
  rwa [← mass_scale,smul_add,smul_smul,mul_div_cancel₀ _ hh] at hg

lemma mix_lower (H : Independent u w b) (X : ℂ × ℂ) :
    ‖X‖^2 * (b/2) ≤ Rayleigh.mass (mix u w X) := by
  rw [Prod.norm_def,mix]
  rcases le_total ‖X.1‖ ‖X.2‖ with h|h
  · rw [max_eq_right h,add_comm]
    exact one_side H.swap h
  rw [max_eq_left h]
  exact one_side H h

lemma mix_residual (hu : Residual M h T a ε u) (hw : Residual M h T a ε w)
    (X : ℂ × ℂ) : Residual M h T a (2 * ‖X‖ * ε) (mix u w X) := by
  intro z
  simp only [mix,defect,map_add,map_smul,inner_add_right,inner_scale_right]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,norm_mul]
  exact (add_le_add (mul_le_mul (norm_fst_le X) (hu z) (norm_nonneg _) (norm_nonneg _))
    (mul_le_mul (norm_snd_le X) (hw z) (norm_nonneg _) (norm_nonneg _))).trans_eq (by ring)

lemma mix_add (u w : graph S.A) (X Y : ℂ × ℂ) : mix u w (X+Y) = mix u w X + mix u w Y := by
  simp only [mix,Prod.fst_add,Prod.snd_add,add_smul]
  abel

lemma mix_scale (u w : graph S.A) (X : ℂ × ℂ) (α : ℂ) :
    mix u w (α • X) = α • mix u w X := by
  simp only [mix,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,smul_add,smul_smul]


end Corner.Doublet
