module
public import Resonant.Ripple.Shift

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


def radial (v : Normal) (f : Wave) : Wave := fun z x =>
  ((2*v.lower z + v.a:ℝ):ℂ) * f z x - dz (dz f) z x

lemma radial_add (v : Normal) (hf : rapidWave f) (hg : rapidWave g) :
    radial v (f+g) = radial v f + radial v g := by
  funext z x
  simp only [radial,add_z hf hg,add_z (dz_rapid hf) (dz_rapid hg),Pi.add_apply]
  ring

lemma radial_scale (v : Normal) (hf : rapidWave f) (α : ℂ) :
    radial v (α • f) = α • radial v f := by
  funext z x
  simp only [radial,smul_z hf,smul_z (dz_rapid hf),Pi.smul_apply,smul_eq_mul]
  ring

namespace Window

variable (q : Window v M)

def transfer (f : Wave) : Wave :=
  (-(2*Complex.I*M.ρ^2) * q.vel) • q.slow f - (((q.t:ℝ):ℂ)*avg (betaZero v M)) • f

def divisor (G : Axis → Wave) : Wave := G 0 - dz (G 1) - (Complex.I*q.vel) • G 2

lemma transfer_add (hf : rapidWave f) (hg : rapidWave g) :
    q.transfer (f+g) = q.transfer f + q.transfer g := by
  rw [transfer,transfer,transfer,q.slow_add hf hg,smul_add,smul_add]
  abel

lemma transfer_scale (hf : rapidWave f) (α : ℂ) : q.transfer (α • f) = α • q.transfer f := by
  rw [transfer,transfer,q.slow_scale hf,smul_sub,smul_comm α,smul_comm α]

lemma central (hb : Envelope.Smooth (betaZero v M)) (hf : rapidWave f) :
    Flux.flatWave v M q.h q.center (q.mode f) =
      q.mode (radial v f + (q.h:ℂ) • q.transfer f -
        ((q.h:ℂ)^2*(M.ρ:ℂ)^2) • q.slow (q.slow f)) := by
  funext z x
  have h₂ := congrFun (congrFun (q.dxx_mode hb hf) z) x
  simp only [mode,Pi.mul_apply,Pi.smul_apply,angular,smul_eq_mul,q.square hb hf] at h₂
  rw [Flux.flatWave,q.dz_mode hf,q.dz_mode (dz_rapid hf),q.center_eq]
  simp only [radial,transfer,mode,Pi.mul_apply,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul,angular]
  push_cast
  linear_combination - (M.ρ:ℂ)^2 * h₂

lemma divergence (hb : Envelope.Smooth (betaZero v M)) (hg : ∀ i, rapidWave (G i)) :
    Flux.divWave q.h (fun i => q.mode (G i)) =
      q.mode (q.divisor G - (q.h:ℂ) • q.slow (G 2)) := by
  funext z x
  have h₂ := congrFun (congrFun (q.dx_mode hb (hg 2)) z) x
  simp only [Flux.divWave,q.dz_mode (hg 1),Pi.smul_apply,smul_eq_mul] at *
  rw [h₂]
  simp only [divisor,shift,mode,Pi.mul_apply,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul,
    angular]
  ring

end Window

lemma moved {E : Window v M → Wave} (hv : Calibrated v) (hm : ModelSmooth M)
    (hb : Envelope.Smooth (betaZero v M)) (he : FiniteWaves E) :
    FiniteWaves (fun q : Window v M => q.transfer (E q)) :=
  (FiniteWaves.scale ((Limited.const (-(2*Complex.I*M.ρ^2))).mul (vel_limit hm))
    (slowed hv hm hb he)).sub
    (FiniteWaves.scale (time_limit.mul (Limited.const (avg (betaZero v M)))) he)


end Corner.Ripple
