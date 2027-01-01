module
public import Resonant.Shear.Actual

@[expose] public noncomputable section
namespace Corner.Shear
open Set Filter Topology Metric MeasureTheory TopologicalSpace Strip Band Asymptotics
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {F G : Strip.Field} {f g a : Line} {v : Normal} {M : Cylinder} {S : Meridian.Scale}
  {k j i n m : ℕ} {r h s t z x y b C : ℝ} {u w e d : Point → ℝ}
  {I J : Axis} {p : Plane} {q : Point}


def leading (M : Cylinder) (p : Plane) : Strip.Matrix :=
  ![![Envelope.potential M p.2 p.1,-volumeZ M p.2,0],
    ![-volumeZ M p.2,0,-M.ρ^2 * (p.1 * twist M p.2)],
    ![0,-M.ρ^2 * (p.1 * twist M p.2),p.1 * warp M p.2]]

lemma kinetic (M : Cylinder) (p : Plane) (i j : Axis) :
    normal1 M p i * Strip.normal j + Strip.normal i * normal1 M p j +
      ((p.1 * warp M p.2 * Strip.tangent i + M.ρ^2 * tangent1 M p i) * Strip.tangent j +
        M.ρ^2 * Strip.tangent i * tangent1 M p j) +
      Envelope.potential M p.2 p.1 * val i * val j = leading M p i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [leading,normal1,tangent1,Strip.normal,Strip.tangent,val]

variable {d₀ : Data 2} {D : Set (Corner.E 2)}

lemma matrix_lin (hv : Calibrated v) (hd : Geometry d₀) (hD : Label d₀ D)
    (hm : PlaneModel v d₀ D M) (i j : Axis) :
    Lin (fun q => change v M q i j) 0 (fun q => leading M q.p i j) := by
  have H := frame hm.1
  have h₁ := ((normal_lin H i).mul (normal_lin H j)).sub
    (Lin.const (Strip.normal i * Strip.normal j))
  have h₂ := (((tangent_lin H).mul (angular_lin H hm.2.1 i)).mul (angular_lin H hm.2.1 j)).sub
    (Lin.const (M.ρ^2 * Strip.tangent i * Strip.tangent j))
  have h₃ := ((potential_lin hv hd hD hm).mul (Lin.const (val i))).mul (Lin.const (val j))
  refine ((h₁.add h₂).add h₃).congr (Eventually.of_forall fun q => ?_) (by ring) ?_
  · simp only [Band.change,zz_eq H hm.2.1,outer]
    ring
  intro q
  rw [← kinetic]
  ring


end Corner.Shear
