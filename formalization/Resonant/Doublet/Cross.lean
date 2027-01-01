module
public import Resonant.Doublet.Comparison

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


lemma mixed (hv : Calibrated v) (hm : ModelSmooth M) (hb : Envelope.Smooth (betaZero v M)) :
    ∃ C > 0, ∀ p : Ripple.Window v M,
      ‖⟪rep (leading p 0),rep (star (leading p 0))⟫_ℂ‖ ≤ C*p.h := by
  obtain ⟨A,hA,ha⟩ := Ripple.tone hv hm hb
  have hl := pos_low hv.2.2.2.2.1
  have hρ := hm.1
  have ht := Meridian.positive
  refine ⟨period*(4*A*A*M.ρ/low v),by positivity,fun p => ?_⟩
  have hg := leading_ok hv hm hb p 0
  rw [(read (Meridian.mem hg)).scalar (read (Meridian.mem (star_rapid hg))),norm_mul,
    Complex.norm_real,Real.norm_of_nonneg ht.le,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ht.le
  change ‖bracket (p.mode (Ripple.ground v)) (star (p.mode (Ripple.ground v)))‖ ≤ _
  rw [Ripple.conjugated]
  change ‖bracket (tensor v.φ p.spinor) (tensor v.φ (star p.spinor))‖ ≤ _
  rw [Ripple.normalize hv]
  have he := Carrier.cross (ha p) (ha p).star
  rw [abs_of_nonpos (by simp : -(p.n:ℝ)-p.n ≤ 0)] at he
  rw [div_mul_eq_mul_div,le_div_iff₀ hl]
  have hh := p.band.1
  unfold meridianK at hh
  have hn := mul_le_mul_of_nonneg_right hh
    (norm_nonneg (Carrier.pair p.spinor (star p.spinor)))
  have hx := mul_le_mul_of_nonneg_right he (mul_pos p.pos hρ).le
  linarith only [hn,hx,mul_nonneg (mul_pos p.pos hρ).le (show 0 ≤ 4*A*A by positivity)]

lemma shape2 (p : Ripple.Window v M) (X : ℂ × ℂ) :
    shape p X 2 = (Complex.I*p.vel) •
      (X.1 • leading p 0 - X.2 • star (leading p 0)) := by
  have hh : leading p 2 = (Complex.I*p.vel) • leading p 0 :=
    smul_mul_assoc _ _ _
  rw [shape,blend,hh]
  funext z x
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.star_apply,Complex.star_def,
    map_mul,Complex.conj_I,Complex.conj_ofReal]
  ring

lemma balance (p : Ripple.Window v M) (X : ℂ × ℂ) (hf : rapidWave (leading p 0)) :
    M.ρ^2 * ‖rep (shape p X 2)‖^2 - p.k^2 * ‖rep (shape p X 0)‖^2 =
      -(4*p.k^2)*(⟪X.1 • rep (leading p 0),X.2 • rep (star (leading p 0))⟫_ℂ).re := by
  have ha := (read (Meridian.mem hf)).smul X.1
  have hb := (read (Meridian.mem (star_rapid hf))).smul X.2
  rw [shape2,← ((ha.sub hb).smul (Complex.I*p.vel)).val,shape,blend,← (ha.add hb).val,
    norm_smul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,
    norm_add_sq (𝕜 := ℂ),norm_sub_sq (𝕜 := ℂ),RCLike.re_to_complex,p.k_eq]
  ring



lemma leading_energy (hv : Calibrated v) (hm : ModelSmooth M) (hb : Envelope.Smooth (betaZero v M)) :
    ∃ C > 0, ∀ p : Ripple.Window v M, ∀ X : ℂ × ℂ, ‖X‖ ≤ 4 →
      |M.ρ^2 * ‖rep (shape p X 2)‖^2 - p.k^2 * ‖rep (shape p X 0)‖^2| ≤ C*p.h := by
  obtain ⟨A,hA,h⟩ := mixed hv hm hb
  have hh := hv.2.2.2.2.1
  refine ⟨4*(high v)^2*(4*(4*A)),by unfold high; positivity,fun p X hX => ?_⟩
  rw [balance p X (leading_ok hv hm hb p 0),abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ 4*p.k^2),
    mul_assoc (4*(high v)^2),mul_assoc 4 (4*A),mul_assoc 4 A]
  have hk := pow_le_pow_left₀ (p.lower hv).le (show p.k ≤ high v from p.band.2) 2
  refine mul_le_mul (mul_le_mul_of_nonneg_left hk (by norm_num))
    ((Complex.abs_re_le_norm _).trans ?_) (abs_nonneg _) (by positivity)
  rw [inner_smul_left,inner_smul_right,norm_mul,norm_mul,RCLike.norm_conj]
  exact mul_le_mul ((norm_fst_le X).trans hX)
    (mul_le_mul ((norm_snd_le X).trans hX) (h p) (norm_nonneg _) (by norm_num))
    (by positivity) (by norm_num)


end Corner.Doublet
