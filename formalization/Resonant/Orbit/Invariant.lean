module
public import Resonant.Orbit.Move

@[expose] public noncomputable section
namespace Corner.Orbit
open Set Filter Topology MeasureTheory
open scoped ContDiff Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {f g w u : Wave} {U V W : WaveJet} {M : Cylinder} {v : Normal}
  {a b c h z x t ε : ℝ} {s : ℂ} {i j k m n : ℕ} {p q : ℝ × ℝ}
open Meridian
variable {S : Scale} {y y₁ : H} {v₀ v₁ : graph S.A}
variable {r r₀ r₁ : Param}


lemma translated (hp : ∀ z, Function.Periodic (f z) period) (p : Plane) :
    cylInt (shift p f) = cylInt f := by
  let G (x : ℝ) := ∫ z, f z x
  have hG : Function.Periodic G period := by
    intro x
    unfold G
    simp_rw [fun z => hp z x]
  have he (x : ℝ) : (∫ z, shift p f z x) = G (x+p.2) :=
    integral_add_right_eq_self (fun z => f z (x+p.2)) p.1
  simp_rw [cylInt,he]
  rw [intervalIntegral.integral_comp_add_right,zero_add,add_comm period,
    hG.intervalIntegral_add_eq _ 0,zero_add]

lemma prod_move (f g : Wave) (r : Param) :
    Meridian.prod (move r f) (move r g) = shift r.1 (Meridian.prod f g) := by
  funext z x
  simp only [Meridian.prod,move_apply,shift,star_mul,mul_assoc]
  rw [← mul_assoc (star (phase _)),phase_cancel,one_mul]

lemma invariant (hf : rapidWave f) (hg : rapidWave g) (r : Param) :
    bracket (move r f) (move r g) = bracket f g := by
  change cylInt (Meridian.prod _ _) = cylInt (Meridian.prod f g)
  rw [prod_move]
  apply translated
  intro z x
  simp only [Meridian.prod,hf.2.1 z x,hg.2.1 z x]

lemma norm_move (hf : rapidWave f) (r : Param) :
    ‖rep (move r f)‖ = ‖rep f‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),(read (mem (move_rapid hf r))).norm_sq,
    (read (mem hf)).norm_sq,waveNorm,waveNorm,invariant hf hf]

lemma move_z (hf : rapidWave f) (r : Param) :
    dz (move r f) = move r (dz f) + (Complex.I*r.2) • move r f := by
  funext z x
  have h₁ := (has_dz hf (z+r.1.1) (x+r.1.2)).scomp z ((hasDerivAt_id' z).add_const r.1.1)
  rw [one_smul] at h₁
  have h₂ := ((phase_deriv r.2 z).mul h₁).deriv
  refine h₂.trans ?_
  simp only [Function.comp_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,move_apply]
  ring

lemma move_x (hf : rapidWave f) (r : Param) :
    dx (move r f) = move r (dx f) := by
  funext z x
  have h₁ := (has_dx hf (z+r.1.1) (x+r.1.2)).scomp x ((hasDerivAt_id' x).add_const r.1.2)
  rw [one_smul] at h₁
  exact (h₁.const_mul (phase (r.2*z))).deriv


end Corner.Orbit
