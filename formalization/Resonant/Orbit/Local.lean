module
public import Resonant.Orbit.Box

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
open scoped BoundedContinuousFunction ENNReal
variable {F G : Plane → ℝ}

variable {φ ψ : Plane → ℂ}

def gate : ContDiffBump (0:ℝ) := ⟨1,2,one_pos,by norm_num⟩
def clipped (z : ℝ) := -(gate z * z)

lemma clipped_eq (hz : z ∈ pane) : clipped z = -z := by
  have h : z ∈ Metric.closedBall (0:ℝ) gate.rIn := by
    rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_of_pos hz.1]
    exact hz.2
  rw [clipped,gate.one_of_mem_closedBall h,one_mul]

lemma clipped_bound (z : ℝ) : |clipped z| ≤ 2 := by
  rw [clipped,abs_neg,abs_mul,abs_of_nonneg gate.nonneg]
  rcases le_total |z| 2 with hz|hz
  · exact (mul_le_of_le_one_left (abs_nonneg _) gate.le_one).trans hz
  · rw [gate.zero_of_le_dist (x := z) (by rwa [Real.dist_eq,sub_zero]),zero_mul]
    norm_num

def compensate (t : ℝ) (p : Plane) := phase (clipped p.1 * t)

lemma compensate_uniform : Uniform compensate := by
  have h : ContDiff ℝ ∞ clipped := (gate.contDiff.mul contDiff_id).neg
  refine ⟨phase_smooth.comp ((h.comp (contDiff_fst.comp contDiff_snd)).mul contDiff_fst),
    fun i _ => ⟨2^i,by positivity,Eventually.of_forall fun t p => ?_⟩⟩
  unfold compensate
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,phase_it,norm_mul,norm_pow,norm_mul,
    Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,phase_norm,one_mul,mul_one]
  exact pow_le_pow_left₀ (abs_nonneg _) (clipped_bound _) _

def compensated (φ : Plane → ℂ) (t : ℝ) : Test :=
  (localTest φ).comp (actL (compensate_uniform.bcf t))

lemma smooth_compensated (φ : Plane → ℂ) : ContDiff ℝ ∞ (compensated φ) :=
  smooth_op (contDiff_const (c := localTest φ))
    ((actL.restrictScalars ℝ).contDiff.comp compensate_uniform.contDiff)

lemma compensated_apply (hφ : Continuous φ) (t : ℝ) (y : H) :
    compensated φ t (action (0,t) y) = localTest φ y := by
  refine induction (P := fun y => compensated φ t (action (0,t) y) = localTest φ y)
    (isClosed_eq ((compensated _ _).continuous.comp (action _).continuous)
      (localTest φ).continuous) (fun f hf => ?_) y
  rw [compensated,ContinuousLinearMap.comp_apply,localTest_apply hφ
    (actL_rep _ (action_rep hf _)),localTest_apply hφ (read (mem hf))]
  apply integral_congr_ae
  filter_upwards [tile_ae] with p hp
  simp only [Uniform.eval,compensate,clipped_eq hp.1,move_apply,Prod.fst_zero,Prod.snd_zero,
    add_zero,← mul_assoc (phase _),← phase_add,neg_mul,mul_comm p.1,neg_add_cancel,
    phase_zero,one_mul]

theorem mean_rapid (hφ : Continuous φ) (hy : Smooth y) : rapidWave (mean φ y) :=
  average_rapid hy (smooth_compensated φ) (compensated_apply hφ)


end Corner.Orbit
