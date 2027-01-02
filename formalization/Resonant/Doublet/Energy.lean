module
public import Resonant.Doublet.Cross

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


lemma distance_sq {y w : H} (h₁ : h ≤ 1) (hd : 0 ≤ d)
    (he : ‖y-w‖ ≤ d*h) (hw : ‖w‖ ≤ C) :
    |‖y‖^2 - ‖w‖^2| ≤ (d + 2*C)*d*h := by
  have hu := (abs_norm_sub_norm_le y w).trans he
  have hn : ‖y‖ + ‖w‖ ≤ d + 2*C := by
    linarith only [abs_le.mp hu,hw,mul_le_of_le_one_right hd h₁]
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ‖y‖+‖w‖),mul_assoc]
  exact mul_le_mul hn hu (by positivity) ((by positivity : 0 ≤ ‖y‖+‖w‖).trans hn)

lemma limit_size (hv : Calibrated v) (hm : ModelSmooth M) (hb : Envelope.Smooth (betaZero v M))
    (i : Axis) :
    ∃ C > 0, ∀ p : Ripple.Window v M, ∀ X : ℂ × ℂ, ‖X‖ ≤ 4 → ‖rep (shape p X i)‖ ≤ C := by
  obtain ⟨B,hB,h⟩ := shape_bound hv hm i 2
  exact ⟨B*Flux.baseSize,mul_pos hB Flux.base_pos,fun p X hX =>
    Flux.Major.bound (h p X hX) (read (Meridian.mem (shape_ok hv hm hb p X i)))⟩

lemma uniform_sq (hv : Calibrated v) (hm : ModelSmooth M) (hb : Envelope.Smooth (betaZero v M))
    (hd : 0 < d) (S : Scale) (i : Axis) :
    ∃ C > 0, ∀ p : Ripple.Window v M, ∀ y : graph S.A, ∀ X, Accurate p y X d →
      |‖jet S p.h i y‖^2 - ‖rep (shape p X i)‖^2| ≤ C*p.h := by
  obtain ⟨B,hB,h⟩ := limit_size hv hm hb i
  exact ⟨(d + 2*B)*d,by positivity,fun p y X hx =>
    distance_sq p.small hd.le (hx.2 i) (h p X hx.1)⟩

theorem kinetic (hv : Calibrated v) (hm : ModelSmooth M) (hb : Envelope.Smooth (betaZero v M))
    (hd : 0 < d) (S : Scale) :
    ∃ C > 0, ∀ p : Ripple.Window v M, ∀ y : graph S.A, ∀ X, Accurate p y X d →
      |(p.h*M.ρ)^2 * ‖Meridian.X S.A y‖^2 - p.k^2 * Rayleigh.mass y| ≤ C*p.h := by
  obtain ⟨A,hA,ha⟩ := uniform_sq hv hm hb hd S 0
  obtain ⟨B,hB,hb'⟩ := uniform_sq hv hm hb hd S 2
  obtain ⟨D,hD,hd'⟩ := leading_energy hv hm hb
  refine ⟨M.ρ^2*B+D+(high v)^2*A,by positivity,fun p y X hx => ?_⟩
  have h₀ := ha p y X hx
  have h₂ := hb' p y X hx
  have he := hd' p X hx.1
  have hk := pow_le_pow_left₀ (p.lower hv).le (show p.k ≤ high v from p.band.2) 2
  have hl := mul_le_mul_of_nonneg_right hk (mul_pos hA p.pos).le
  have hJ : jet S p.h 0 y = J S.A y := by
    change ((1:ℝ):ℂ) • J S.A y = _
    rw [Complex.ofReal_one,one_smul]
  have hX : jet S p.h 2 y = (p.h:ℂ) • Meridian.X S.A y := rfl
  rw [hJ] at h₀
  rw [hX,norm_smul,Complex.norm_real,Real.norm_of_nonneg p.pos.le] at h₂
  have hu := mul_le_mul_of_nonneg_left h₀ (sq_nonneg p.k)
  have hw := mul_le_mul_of_nonneg_left h₂ (sq_nonneg M.ρ)
  rw [← abs_of_nonneg (sq_nonneg p.k),← abs_mul,abs_of_nonneg (sq_nonneg p.k)] at hu
  rw [← abs_of_nonneg (sq_nonneg M.ρ),← abs_mul,abs_of_nonneg (sq_nonneg M.ρ)] at hw
  rw [Rayleigh.mass,abs_le]
  constructor <;> linarith only [abs_le.mp hu,abs_le.mp hw,abs_le.mp he,hl]


end Corner.Doublet
