module
public import Resonant.ShapeRemainder.Upgrade

@[expose] public noncomputable section
namespace Corner.ShapeRead
open Set Filter Topology Metric MeasureTheory Meridian Strip Away Mixed
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open ShapeBox (Hub)
open ShapeOrbit (observe)
open Orbit (translate grad action coefficientX coefficientZ localTest)
variable {i j k l m n : ℕ} {x z t : ℝ} {p q : Plane} {f : Wave} {y : Hub} {u : H}
  {W : Plane → Wave} {G : Hub → H} {ι : Type} {R : Regime ι} {b : Bool}

abbrev Quad := (H × H) × H × H

def full (u : H) : Quad :=
  ((u,grad (0,1) u),grad (1,0) u,grad (0,1) (grad (1,0) u))

def pairTest (p : Plane) (φ ψ : Plane → ℂ) : H × H →L[ℝ] ℂ :=
  (((localTest φ).comp (translate p)).restrictScalars ℝ).comp (ContinuousLinearMap.fst ℝ _ _) +
  (((localTest ψ).comp (translate p)).restrictScalars ℝ).comp (ContinuousLinearMap.snd ℝ _ _)

def readAt (p : Plane) : Quad →L[ℝ] ℂ :=
  (pairTest p (fun _ => 1) coefficientX).comp (ContinuousLinearMap.fst ℝ _ _) +
  (pairTest p coefficientZ (coefficientX * coefficientZ)).comp (ContinuousLinearMap.snd ℝ _ _)

def bound := (‖localTest (fun _ => 1)‖ + ‖localTest coefficientX‖) +
  (‖localTest coefficientZ‖ + ‖localTest (coefficientX * coefficientZ)‖)

lemma bound_nonneg : 0 ≤ bound := by unfold bound; positivity

lemma pair_le (p : Plane) (φ ψ : Plane → ℂ) (w : H × H) :
    ‖pairTest p φ ψ w‖ ≤ (‖localTest φ‖ + ‖localTest ψ‖)*‖w‖ := by
  change ‖localTest φ (action (p,0) w.1) + localTest ψ (action (p,0) w.2)‖ ≤ _
  rw [add_mul]
  apply (norm_add_le ..).trans
  apply add_le_add
  · apply ((localTest φ).le_opNorm _).trans
    rw [LinearIsometry.norm_map]
    exact mul_le_mul_of_nonneg_left (norm_fst_le w) (norm_nonneg _)
  apply ((localTest ψ).le_opNorm _).trans
  rw [LinearIsometry.norm_map]
  exact mul_le_mul_of_nonneg_left (norm_snd_le w) (norm_nonneg _)

lemma readAt_le (p : Plane) : ‖readAt p‖ ≤ bound := by
  apply ContinuousLinearMap.opNorm_le_bound _ bound_nonneg
  intro w
  change ‖pairTest p (fun _ => 1) coefficientX w.1 +
    pairTest p coefficientZ (coefficientX*coefficientZ) w.2‖ ≤ _
  rw [bound,add_mul]
  exact (norm_add_le ..).trans (add_le_add
    ((pair_le ..).trans (mul_le_mul_of_nonneg_left (norm_fst_le w) (by positivity)))
    ((pair_le ..).trans (mul_le_mul_of_nonneg_left (norm_snd_le w) (by positivity))))

lemma recover (hf : rapidWave f) (p : Plane) :
    readAt p (full (rep f)) = f p.1 p.2 := by
  have hg : Orbit.Smooth (rep f) := (Orbit.smooth_action hf).contDiffAt
  have he := rapid_ext (Orbit.reconstructed hg) hf (hg.recover.unique (read (Meridian.mem hf)))
  change Orbit.reconstruct (rep f) p.1 p.2 = _
  rw [he]

end Corner.ShapeRead
