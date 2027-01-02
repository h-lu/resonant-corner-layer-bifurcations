module
public import Resonant.Ripple.Cancel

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
open Envelope


namespace Window

variable (q : Window v M)

def rem (U V : ℝ → Line) : Wave :=
  ((q.t:ℝ):ℂ) • q.transfer (q.adjust U V) -
    (M.ρ:ℂ)^2 • q.slow (q.slow (q.amp U V)) - ((q.t:ℝ):ℂ) • q.slow (q.flow 2)

def wave (U V : ℝ → Line) := q.mode (q.amp U V)

def rows (i : Axis) := q.mode (q.flow i)

theorem defect (hv : Calibrated v) (hm : ModelSmooth M) (hc : Corrections v M U V)
    (hf : Symbolic 2 (Envelope.first M)) :
    Flux.total v M q.h q.t q.center (q.wave U V) q.rows =
      (q.h:ℂ)^2 • q.mode (q.rem U V) := by
  have hg := ground_ok hv
  have hj := (adjust_finite hv hm hc).rapid q
  have hw := (amp_finite hv hm hc).rapid q
  have hr := fun i => (flow_finite hv hm hf i).rapid q
  unfold rows
  rw [Flux.total,wave,q.central hc.beta hw,q.divergence hc.beta hr]
  have he : radial v (q.amp U V) = ((q.h:ℂ)*((q.t:ℝ):ℂ)) • radial v (q.adjust U V) := by
    rw [amp,radial_add _ hg (smul_rapid hj _),radial_ground hv,zero_add,radial_scale _ hj]
  have hk : q.transfer (q.amp U V) = q.transfer (ground v) +
      ((q.h:ℂ)*((q.t:ℝ):ℂ)) • q.transfer (q.adjust U V) := by
    rw [amp,q.transfer_add hg (smul_rapid hj _),q.transfer_scale hj]
  rw [he,hk]
  funext z x
  have ha := congrFun (congrFun (q.cancel hv hm hc) z) x
  simp only [mode,rem,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,Pi.mul_apply,smul_eq_mul,
    Pi.zero_apply,angular] at ha ⊢
  linear_combination (q.h:ℂ) * q.spinor x * ha

end Window

lemma rem_finite (hv : Calibrated v) (hm : ModelSmooth M) (hc : Corrections v M U V)
    (hf : Symbolic 2 (Envelope.first M)) : FiniteWaves (fun q : Window v M => q.rem U V) :=
  ((FiniteWaves.scale time_limit (moved hv hm hc.beta (adjust_finite hv hm hc))).sub
    (.scale (Limited.const ((M.ρ:ℂ)^2)) (slowed hv hm hc.beta
      (slowed hv hm hc.beta (amp_finite hv hm hc))))).sub
    (.scale time_limit (slowed hv hm hc.beta (flow_finite hv hm hf 2)))

theorem quadratic (hv : Calibrated v) (hm : ModelSmooth M) (hc : Corrections v M U V)
    (hf : Symbolic 2 (Envelope.first M)) :
    ∃ C > 0, ∀ q : Window v M,
      Flux.Major (Flux.total v M q.h q.t q.center (q.wave U V) q.rows) (C*q.h^2) := by
  obtain ⟨C,hC,he⟩ := (rem_finite hv hm hc hf).phase_bound Window.unit
  refine ⟨C,hC,fun q => ?_⟩
  rw [q.defect hv hm hc hf]
  intro z x
  simp only [Pi.smul_apply,smul_eq_mul,norm_mul,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg q.pos.le]
  rw [mul_left_comm,mul_comm C]
  exact mul_le_mul_of_nonneg_left (he q z x) (sq_nonneg _)


end Corner.Ripple
