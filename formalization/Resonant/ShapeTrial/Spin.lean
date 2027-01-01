module
public import Resonant.ShapeTrial.Residual

@[expose] public noncomputable section
namespace Corner.ShapeTrial
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open ShapeAmp ShapeFlow ShapePencil
open ShapeODE (Profile Sector Growing)
open Ripple (Limited radial radial_ground)
open ShapeZone (step momentum)
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {S : Scale}
  {a b h t x z r s c C ρ ε δ k : ℝ} {l m n j i : ℕ} {p : Plane}
  {F G U V : Profile} {m₀ : ℤ} {B : ShapeStrip.Block v P}
  {A : Terms} {e : Energy} {Z : Entries} {W : Powers}
  {L : ShapeAmp.Action} {i₀ j₀ : Axis} {α β : ℂ} {f g w u : Wave}
variable {D : Slab I} {q : Window D} {X Y : Window D → Wave} {d r₀ : Window D → ℂ}

namespace Window
variable (q : Window D)

lemma add (f g : Wave) : q.mode (f+g) = q.mode f + q.mode g := by
  funext z x; exact mul_add _ _ _

lemma sub (f g : Wave) : q.mode (f-g) = q.mode f - q.mode g := by
  funext z x; exact mul_sub _ _ _

lemma scale (α : ℂ) (f : Wave) : q.mode (α • f) = α • q.mode f := by
  funext z x; exact mul_left_comm _ _ _

lemma mode_norm (f : Wave) (z x : ℝ) : ‖q.mode f z x‖ = ‖f z x‖ := by
  rw [mode,ShapeFrame.spin,norm_mul,Orbit.phase_norm,one_mul]

lemma dz_mode (hf : rapidWave f) : dz (q.mode f) = q.mode (dz f) :=
  funext fun z => funext fun x => ((has_dz hf z x).const_mul (phase (q.n*x))).deriv

lemma dx_mode (hf : rapidWave f) :
    dx (q.mode f) = q.mode ((Complex.I * (q.n:ℂ)) • f + dx f) := by
  funext z x
  change deriv ((fun t => phase (q.n*t)) * f z) x = _
  rw [((Orbit.phase_deriv q.n x).mul (has_dx hf z x)).deriv]
  simp only [mode,ShapeFrame.spin,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Complex.ofReal_natCast]
  ring

lemma second (hf : rapidWave f) :
    dx (dx (q.mode f)) = q.mode (-((q.n:ℂ)^2) • f +
      (2*Complex.I*(q.n:ℂ)) • dx f + dx (dx f)) := by
  rw [q.dx_mode hf,q.dx_mode (add_rapid (smul_rapid hf _) (dx_rapid hf)),
    Ripple.add_x (smul_rapid hf _) (dx_rapid hf),Ripple.smul_x hf]
  congr 1
  rw [smul_add,smul_smul,← sq,mul_pow,Complex.I_sq,neg_one_mul]
  module

lemma part (hf : rapidWave f) (i : Axis) :
    Flux.part q.h (q.mode f) i = q.mode (front i q.p f + (q.h:ℂ) • back i q.p f) := by
  fin_cases i
  · change ((1:ℝ):ℂ) • q.mode f = q.mode (f + (q.h:ℂ) • (0:Wave))
    simp only [Complex.ofReal_one,one_smul,smul_zero,add_zero]
  · change ((1:ℝ):ℂ) • dz (q.mode f) = q.mode (dz f + (q.h:ℂ) • (0:Wave))
    rw [Complex.ofReal_one,one_smul,smul_zero,add_zero,q.dz_mode hf]
  change (q.h:ℂ) • dx (q.mode f) = q.mode (vel q.p • f + (q.h:ℂ) • dx f)
  rw [q.dx_mode hf,← q.scale,smul_add,smul_smul,q.vel_eq]

lemma divergence {G : Axis → Wave} (hg : ∀ i, rapidWave (G i)) :
    Flux.divWave q.h (fun i => q.mode (G i)) =
      q.mode (divisor q.p G - (q.h:ℂ) • dx (G 2)) := by
  change q.mode (G 0) - dz (q.mode (G 1)) - (q.h:ℂ) • dx (q.mode (G 2)) = _
  rw [q.dz_mode (hg 1),q.dx_mode (hg 2),← q.scale,smul_add,smul_smul,
    ← q.vel_eq,← q.sub,← q.sub,divisor]
  congr 1
  abel

lemma central (hρ : M.ρ = q.ρ) (hf : rapidWave f) (v : Normal) (n : ℕ) :
    Flux.flatWave v M q.h (q.center v) (q.mode f) =
      q.mode (radial v f + (q.h:ℂ) • power free (n+2) q f) := by
  rw [power,Triangular.two_terms _ _ _ (fun _ => rfl),free,free]
  funext z x
  rw [Flux.flatWave,q.dz_mode hf,q.dz_mode (dz_rapid hf),q.second hf,hρ]
  simp only [radial,velocity,ShapeFlow.link,mom,p,center,k,momentum,mode,ShapeFrame.spin,
    Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  push_cast
  ring

end Window

end Corner.ShapeTrial
