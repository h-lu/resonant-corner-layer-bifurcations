module
public import Resonant.Ripple.Window

@[expose] public noncomputable section
namespace Corner.Ripple
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {M : Cylinder} {v : Normal} {L : Levels}
  {u w f g : Wave} {y y' : H} {r s : graph S.A} {a h t b c C : ℝ}
  {i j : Axis} {p : Plane} {z x : ℝ} {G : Axis → Wave} {α β : ℂ}
open Carrier
variable {ι : Type} {F G₀ : ι → Wave} {d e : ι → ℂ} {l : ℝ → ℂ}
variable {q : Window v M} {U V : ℝ → Line} {m : ℕ}


def drift (v : Normal) (M : Cylinder) : Line := fun x => avg (betaZero v M) - betaZero v M x

lemma smooth_drift (hb : Envelope.Smooth (betaZero v M)) :
    Envelope.Smooth (drift v M) :=
  ⟨contDiff_const.sub hb.1,fun x => by simp only [drift,hb.2 x]⟩

lemma circular_real {r : Line} (hr : Envelope.Smooth r) :
    Circular (fun x => (r x:ℂ)) :=
  ⟨Complex.ofRealCLM.contDiff.comp hr.1,fun x => by rw [hr.2 x]⟩

lemma sup_real {r : Line} (hr : Envelope.Smooth r) :
    ∃ C > 0, ∀ x, |r x| ≤ C := by
  simpa only [Complex.norm_real,Real.norm_eq_abs] using (circular_real hr).bound

namespace Window

variable (q : Window v M)

def bend := Envelope.profile v M q.t q.k
def spinor : ℝ → ℂ := (fun x => phase (q.n*x)) * (phase ∘ q.bend)

lemma regular (hb : Envelope.Smooth (betaZero v M)) : Envelope.Smooth q.bend :=
  Envelope.profile_reg hb _ _

lemma gradient (hb : Envelope.Smooth (betaZero v M)) :
    deriv q.bend = fun x => q.ratio * drift v M x := by
  funext x
  rw [bend,(Envelope.profile_d hb _ _ x).deriv,drift,ratio]
  ring

lemma spinor_circ (hb : Envelope.Smooth (betaZero v M)) : Circular q.spinor :=
  (Carrier.harmonic q.n).circ.mul ⟨Orbit.phase_smooth.comp (q.regular hb).1,
    fun x => by simp only [Function.comp_apply,(q.regular hb).2 x]⟩

lemma unit (x : ℝ) : ‖q.spinor x‖ = 1 := by
  simp only [spinor,Pi.mul_apply,Function.comp_apply,norm_mul,Orbit.phase_norm,mul_one]

lemma spinor_d (hb : Envelope.Smooth (betaZero v M)) (x : ℝ) :
    HasDerivAt q.spinor
      ((Complex.I * q.n + Complex.I * q.ratio * drift v M x) * q.spinor x) x := by
  have h := ((Orbit.phase_smooth.comp (q.regular hb).1).differentiable (by simp) x).hasDerivAt
  rw [spin_deriv (q.regular hb).1,q.gradient hb] at h
  convert (Orbit.phase_deriv q.n x).mul h using 1
  · rfl
  simp only [spinor,Pi.mul_apply,Function.comp_apply,Complex.ofReal_mul,Complex.ofReal_natCast]
  ring

end Window

theorem tone (hv : Calibrated v) (hm : ModelSmooth M) (hb : Envelope.Smooth (betaZero v M)) :
    ∃ C > 0, ∀ q : Window v M, Tone q.n C q.spinor := by
  have hp := smooth_drift hb
  obtain ⟨A,hA,ha⟩ := sup_real hp
  obtain ⟨B,hB,hb'⟩ := sup_real (r := deriv (drift v M))
    ⟨(contDiff_infty_iff_deriv.mp hp.1).2,deriv_periodic hp.2⟩
  let R := 1 / (2*M.ρ*Passage.low v)
  have hR : 0 < R := by
    have h₀ := hm.1
    have h₁ := Passage.pos_low hv.2.2.2.2.1
    unfold R
    positivity
  let D := R*(A+B)
  refine ⟨4*1*(1+D+D*D),by unfold D; positivity,fun q => ?_⟩
  have hg : ∀ x, |deriv q.bend x| ≤ D := by
    intro x
    rw [q.gradient hb,abs_mul]
    exact mul_le_mul (q.ratio_bound hv hm) ((ha x).trans (le_add_of_nonneg_right hB.le))
      (abs_nonneg _) hR.le
  have hh : ∀ x, |deriv (deriv q.bend) x| ≤ D := by
    intro x
    rw [q.gradient hb,((hp.1.differentiable (by simp) x).hasDerivAt.const_mul q.ratio).deriv,abs_mul]
    exact mul_le_mul (q.ratio_bound hv hm) ((hb' x).trans (le_add_of_nonneg_left hA.le))
      (abs_nonneg _) hR.le
  simpa only [add_zero,Window.spinor] using (Carrier.harmonic q.n).mul (spin (q.regular hb).1 (q.regular hb).2 hg hh)


end Corner.Ripple
