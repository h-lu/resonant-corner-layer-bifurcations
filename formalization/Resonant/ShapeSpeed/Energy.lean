module
public import Resonant.ShapeSpeed.Path

@[expose] public noncomputable section
namespace Corner.ShapeSpeed
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}
open ShapeStrip GroundBand Rayleigh
variable {B : Block v P} {u : graph S.A} {σ τ : Bool} {γ D : ℝ}

def spin (σ : Bool) (h : ℝ) (m : ℕ) := if σ then (h*m)^2 else 0

lemma stretch (σ : Bool) (q : Plane) :
    HasDerivAt (fun t => ((path σ q t).2 * (path σ q t).1)^2)
      (2 * (q.2*q.1)^2) 0 := by
  have he : (fun t => ((path σ q t).2 * (path σ q t).1)^2) =
      (fun t => (q.2*q.1*Real.exp t)^2) := by
    funext t
    cases σ <;> simp [path] <;> ring
  rw [he]
  convert ((Real.hasDerivAt_exp 0).const_mul (q.2*q.1)).pow 2 using 1
  norm_num
  ring

lemma axis_deriv (σ : Bool) (q : Plane) (m : ℕ) :
    HasDerivAt (fun t => ((path σ q t).2 * m)^2) (2 * spin σ q.2 m) 0 := by
  cases σ
  · simpa [path,spin] using hasDerivAt_const (0 : ℝ) ((q.2*m)^2)
  convert (((Real.hasDerivAt_exp 0).const_mul q.2).mul_const (m:ℝ)).pow 2 using 1
  · rfl
  norm_num [spin]
  ring

lemma center_deriv (B : Block v P) (σ : Bool) (q : Plane) (u : graph S.A) :
    HasDerivAt (fun t => energy (central S (B.Y (path σ q t).1) (path σ q t).2) u)
      (2 * angularEnergy (B.Y q.1) q.2 u) 0 := by
  simp_rw [Rungs.central_eq]
  rw [angularEnergy,← mul_assoc]
  exact ((((stretch σ q).sub_const 1).mul_const (‖Meridian.X S.A u‖^2)).const_add
    (‖u‖^2)).sub_const (S.d * Rayleigh.mass u)

lemma operator_deriv (H : B.OpenAt q.1 q.2) (u : graph S.A) (σ : Bool) (m : ℕ) :
    HasDerivAt (fun t => energy (B.op S m (path σ q t)) u)
      (2 * angularEnergy (B.Y q.1) q.2 u + energy (variation B S σ q) u +
        (2 * spin σ q.2 m) * Rayleigh.mass u) 0 := by
  simp only [Block.op,← Rungs.endpoint,Rungs.along,one_mul]
  exact ((center_deriv B σ q u).add (patch_deriv H u σ)).add
    ((axis_deriv σ q m).mul_const (Rayleigh.mass u))

end Corner.ShapeSpeed
