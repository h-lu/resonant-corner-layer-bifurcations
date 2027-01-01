module
public import Resonant.WaveDecay.Parts

@[expose] public noncomputable section
namespace Corner.WaveDecay
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open RayPath (State spatial Symbol)
variable {n m : ℕ} {x y p q v w : E n} {r t h C : ℝ} {z : State n} {A : Symbol n}
open PathCalc (Arc path primitive post)
open WavePhase (Phase Chord linear)
open Virial (divergence)
open Physical (standard)
variable {F : Phase A} {b : Chord n} {u : E n × E n} {k : ℕ} {θ : ℝ}
variable {a : Param n} {f g : E n → ℝ} {X : E n → E n}

open Real (cos sin)
open scoped Real

def field (F : Phase A) (a : Param n) (k : ℕ) := (fun p => result F k (a,p)) • speed F a

lemma by_parts (hg : Good F a.1) (k : ℕ) (h θ : ℝ) (p : E n) :
    divergence ((fun p => sin (angle F a.1 h θ p)) • field F a k) p =
      (⟪a.1.1-a.1.2,a.2⟫/h)*wave F a k h θ p - wave F a (k+1) h (θ+π/2) p := by
  have ht := (angle_reg F a.1 h θ).differentiable (by simp) p
  have hs := (Real.hasDerivAt_sin _).comp_hasFDerivAt p ht.hasFDerivAt
  have hx : DifferentiableAt ℝ (field F a k) p :=
    ((slice hg k).smul (slice_speed hg)).differentiable (by simp) _
  erw [Virial.divergence_smul hs.differentiableAt hx,hs.fderiv]
  change sin (angle F a.1 h θ p) * result F (k+1) (a,p) +
    cos (angle F a.1 h θ p) * fderiv ℝ (angle F a.1 h θ) p (result F k (a,p) • speed F a p) = _
  rw [map_smul,angle_deriv hg.1,smul_eq_mul,wave,wave,
    show angle F a.1 h (θ+π/2) p = angle F a.1 h θ p + π/2 by unfold angle; ring,
    Real.cos_add_pi_div_two]
  ring

lemma recursion (hg : Good F a.1) (k : ℕ) (h θ : ℝ) :
    (⟪a.1.1-a.1.2,a.2⟫/h) * (∫ p, wave F a k h θ p) =
    ∫ p, wave F a (k+1) h (θ+π/2) p := by
  have hf : ContDiff ℝ 1 (field F a k) := ((slice hg k).smul (slice_speed hg)).of_le (by simp)
  have hc : HasCompactSupport (field F a k) :=
    (compact F a k).of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_subset_left (fun p => result F k (a,p)) (speed F a))
  have hs : ContDiff ℝ 1 (fun p => sin (angle F a.1 h θ p)) :=
    Real.contDiff_sin.comp ((angle_reg F a.1 h θ).of_le (by simp))
  have ht := total (hs.smul hf)
    (hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_subset_right (fun p => sin (angle F a.1 h θ p)) (field F a k)))
  simp_rw [by_parts hg] at ht
  rw [integral_sub ((wave_int hg k h θ).const_mul _) (wave_int hg _ _ _),integral_const_mul] at ht
  exact sub_eq_zero.mp ht

end Corner.WaveDecay
