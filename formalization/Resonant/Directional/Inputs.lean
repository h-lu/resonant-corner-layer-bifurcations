module
public import Resonant.Directional.Transfer
public import Resonant.RankOne.Inputs

@[expose] public noncomputable section
namespace Corner.Directional
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
variable {N : ℕ} {B : Base N} {d : Data N} {U F : Family N} {χ : RealChart N}
  {φ ψ g : Field N} {u v w : X B} {i : ℕ} {h H a b δ r t x y μ L A₀ T p K β : ℝ}


def potD (B : Base N) (d : Data N) (U : Family N) (H t : ℝ) :=
  ((timeH H t)^2)⁻¹ • sectionAt B (fun y => Z d U (timeH H y)) t
def errD (B : Base N) (d : Data N) (U : Family N) (H : ℝ) :=
  sectionAt B (fun y => residual d U (timeH H y))
def vecD (B : Base N) (χ : RealChart N) := sectionAt B χ.ψ
def waveD (B : Base N) (χ : RealChart N) (t x : ℝ) := restrict B (χ.w t x)
def opD (B : Base N) (d : Data N) (U : Family N) (χ : RealChart N) (H t : ℝ) :=
  right (timeH H t) (potD B d U H t) (χ.b t) (vecD B χ t)
def massD (B : Base N) (χ : RealChart N) (t : ℝ) := moment (vecD B χ t)
def parD (B : Base N) (d : Data N) (U : Family N) (χ : RealChart N) (H δ t : ℝ) :=
  ScalarModel.scaled δ (massD B χ t) (χ.b t) (opD B d U χ H t) (vecD B χ t)
    (errD B d U H t) (pair B (vecD B χ t))
def spanD (B : Base N) (χ : RealChart N) (δ t : ℝ) := massD B χ t * δ^5

namespace Slice
variable (s : Slice B d U χ H L T t)
include s

lemma vec_real : Realizes B (χ.ψ t) (vecD B χ t) := s.vector_joint.represent.self_of_nhds
lemma err_real : Realizes B (residual d U (timeH H t)) (errD B d U H t) :=
  s.error.represent.self_of_nhds

lemma wave_real (hx : |x| ≤ H^T) : Realizes B (χ.w t x) (waveD B χ t x) :=
  restrict_real (fun _ hy => ((s.wave_classical hx).1 _ (s.closed.symm ▸ hy)).continuousAt.continuousWithinAt)

lemma pot_eq : potD B d U H t = Crossing.potential s.physical U (timeH H t) := by
  apply ContinuousMap.ext
  intro x
  have hc : Z d U (timeH H t) x = sectionAt B (fun y => Z d U (timeH H y)) t x :=
    s.potential.represent.self_of_nhds x
  change ((timeH H t)^2)⁻¹ * _ = _
  have he : Z d U (timeH H t) x / (timeH H t)^2 =
      Crossing.potential s.physical U (timeH H t) x :=
    s.regular.eval x
  exact (congrArg (((timeH H t)^2)⁻¹ * ·) hc.symm).trans ((inv_mul_eq_div _ _).trans he)

lemma mass_eq : massD B χ t = χ.M₃ d t := by
  rw [massD,moment,pair_cube s.vec_real,RealChart.M₃,cube,cube,s.domain]

lemma positive : 0 < massD B χ t := s.mass_eq.symm ▸ s.frame.2.2.2.2

lemma op_eq : opD B d U χ H t =
    right (B := s.physical) (timeH H t) (Crossing.potential s.physical U (timeH H t))
      (χ.b t) (vecD B χ t) := by
  rw [opD,s.pot_eq]
  exact (right_alter s.mean _ _ _ _).symm

end Slice
end Corner.Directional
