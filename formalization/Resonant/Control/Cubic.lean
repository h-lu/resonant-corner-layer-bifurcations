module
public import Resonant.Control.Clock

@[expose] public noncomputable section
namespace Corner.Control
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 420000
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {F G : Controls → X} {A : Controls → X →L[ℝ] Y} {U : Controls → Y}
  {a b c C K L h : ℝ} {H : ℕ → ℝ} {n i : ℕ}
  {f g : ℕ → Controls → X} {u : ℕ → Controls → Y} {T : ℕ → Controls → X →L[ℝ] Y}
open Directional
variable {hh : Down H} {P Q : ℕ → Controls → ℝ → X}
  {R : ℕ → Controls → ℝ → Y} {S : ℕ → Controls → ℝ → ℝ}
  {W : ℕ → Controls → ℝ → X →L[ℝ] Y} {s : ℕ → ℝ}

variable {ν : ℕ → ℝ} {G : ℕ → Controls → Line}

lemma Rapid.left {f g : ℕ → Controls → ℝ} (hf : Rapid H f) (hg : Poly H g) (hh : Down H) :
    Rapid H (fun i r => f i r * g i r) := by
  refine (hf.mul hg hh).congr ?_
  exact Eventually.of_forall fun _ _ _ _ _ => Eventually.of_forall fun _ => mul_comm ..

structure Cubic (hh : Down H) (ν s : ℕ → ℝ) (G : ℕ → Controls → Line) : Prop where
  small : Rapid H (fun i _ => s i)
  ratio : Poly H (fun i _ => s i / ν i)
  regular : Track hh (fun i r t => G i r (s i*t))

namespace Cubic
variable (hc : Cubic hh ν s G)
include hc

lemma base : Rapid H (fun i r => (s i^3 * G i r 0) / ν i) := by
  have hs := hc.small
  have hg := hc.regular.start
  simp only [mul_zero] at hg
  refine (hs.left (hs.poly.mul (hc.ratio.mul hg hh) hh) hh).congr ?_
  exact Eventually.of_forall fun _ _ _ _ _ => Eventually.of_forall fun _ => by
    simp only [div_eq_mul_inv]; ring

lemma first : Rapid H (fun i r => deriv (fun t => s i^3 * G i r t) 0 / ν i) := by
  have hp := Track.unscale (g := G) (s := s) hc.regular 1
  refine (hc.small.left (hc.ratio.mul hp hh) hh).congr ?_
  refine Eventually.of_forall fun _ _ _ _ _ => Eventually.of_forall fun _ => ?_
  rw [deriv_const_mul_field,smul_eq_mul,iteratedDeriv_one]
  simp only [div_eq_mul_inv]; ring

lemma second : Rapid H (fun i r => iteratedDeriv 2 (fun t => s i^3 * G i r t) 0) := by
  have hp := Track.unscale (g := G) (s := s) hc.regular 2
  refine (hc.small.left hp hh).congr ?_
  refine Eventually.of_forall fun _ _ _ _ _ => Eventually.of_forall fun _ => ?_
  rw [iteratedDeriv_const_mul_field,smul_eq_mul]
  ring

end Cubic


end Corner.Control
