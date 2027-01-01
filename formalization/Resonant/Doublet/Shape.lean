module
public import Resonant.Doublet.Jet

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
variable {d₁ : Data 2} {D₁ : Set (Corner.E 2)} {U V : ℝ → Line}
variable {p₁ : Ripple.Window v M} {i₀ j₀ : Axis}


def leading (p : Ripple.Window v M) (i : Axis) : Wave := p.mode (p.front i)
def shape (p : Ripple.Window v M) (X : ℂ × ℂ) (i : Axis) : Wave := blend X (leading p i)

lemma front_finite (hv : Calibrated v) (hm : ModelSmooth M) (i : Axis) :
    Ripple.FiniteWaves (fun p : Ripple.Window v M => p.front i) := by
  have hg := Ripple.ground_ok hv
  fin_cases i
  · exact .fixed hg
  · exact .fixed (show rapidWave (axial (deriv v.φ)) by rw [← Ripple.slope_ground hv]; exact dz_rapid hg)
  exact .scale ((Ripple.Limited.const Complex.I).mul (Ripple.vel_limit hm)) (.fixed hg)

lemma leading_ok (hv : Calibrated v) (hm : ModelSmooth M) (hb : Envelope.Smooth (betaZero v M))
    (p : Ripple.Window v M) (i : Axis) : rapidWave (leading p i) :=
  p.mode_rapid hb ((front_finite hv hm i).rapid p)

lemma shape_ok (hv : Calibrated v) (hm : ModelSmooth M) (hb : Envelope.Smooth (betaZero v M))
    (p : Ripple.Window v M) (X : ℂ × ℂ) (i : Axis) : rapidWave (shape p X i) :=
  blend_ok (leading_ok hv hm hb p i) X

theorem shape_bound (hv : Calibrated v) (hm : ModelSmooth M) (i : Axis) (m : ℕ) :
    ∃ C > 0, ∀ p : Ripple.Window v M, ∀ X : ℂ × ℂ, ‖X‖ ≤ 4 → ∀ z x,
      (1+|z|)^m * ‖shape p X i z x‖ ≤ C := by
  obtain ⟨A,hA,h⟩ := (front_finite hv hm i).bound m
  refine ⟨8*A,by positivity,fun p X hX z x => ?_⟩
  have hh := blend_le hX (leading p i) z x
  refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans ?_
  rw [mul_left_comm]
  simp only [leading,Ripple.Window.mode,Pi.mul_apply,Meridian.angular,norm_mul,p.unit,mul_one]
  exact mul_le_mul_of_nonneg_left (h p z x) (by norm_num)

theorem leading_error (hv : Calibrated v) (hm : ModelSmooth M)
    (hc : Envelope.Corrections v M U V) :
    ∃ C > 0, ∀ p : Ripple.Window v M, ∀ i,
      Flux.Major (Flux.part p.h (p.wave U V) i - leading p i) (C*p.h) := by
  choose A ha h using fun i => (Ripple.rear_finite hv hm hc i).phase_bound Ripple.Window.unit
  refine ⟨∑ i, A i,Finset.sum_pos (fun i _ => ha i) Finset.univ_nonempty,fun p i => ?_⟩
  rw [p.parts hv hm hc,leading,Ripple.Window.mode,Ripple.Window.mode,add_mul,add_sub_cancel_left,
    smul_mul_assoc]
  intro z x
  simp only [Pi.smul_apply,smul_eq_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg p.pos.le]
  rw [mul_left_comm,mul_comm _ p.h]
  exact mul_le_mul_of_nonneg_left ((h i p z x).trans
    (Finset.single_le_sum (f := A) (fun j _ => (ha j).le) (Finset.mem_univ i))) p.pos.le


end Corner.Doublet
