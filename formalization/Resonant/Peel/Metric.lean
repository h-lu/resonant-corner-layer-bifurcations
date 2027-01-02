module
public import Resonant.Peel.Difference

@[expose] public noncomputable section
namespace Corner.Peel
open Set Filter Topology Metric MeasureTheory TopologicalSpace Strip Band Shear Asymptotics
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {F G : Strip.Field} {f g a : Line} {v : Normal} {M : Cylinder} {S : Meridian.Scale}
  {k j i n m : ℕ} {r h s t z x y b C : ℝ} {u w e d : Point → ℝ}
  {I J : Axis} {p : Plane} {q : Point} {A : ℕ → Strip.Field} {l : ℤ}
  {d₁ : Data 2} {D : Set (Corner.E 2)} {U : Family 2}
open Envelope
variable {Y : Coeff 2}


lemma vertical (H : Strip.Frame M) : Jet (fun q => rateZ M q.h q.p) := by
  apply (Jet.time.mul (Jet.slide ((Band.log_smooth H).partial (1,0)))).congr
  filter_upwards [FormSpeed.chain_local H] with q hh
  rw [rateZ,hh.self_of_nhds,show rescale q.h (1,0) = q.h • ((1,0):Strip.Plane) by
    apply Prod.ext <;> simp [rescale],map_smul,smul_eq_mul]
  rfl

lemma drift (H : Strip.Frame M) : Jet (fun q => Strip.drift M q.p) := by
  simp_rw [Shear.drift_eq]
  exact Jet.space.mul (Jet.core (twist_reg H))

lemma angular (H : Strip.Frame M) : Jet (fun q => rateX M q.h q.p) := by
  apply ((Jet.slide ((Band.log_smooth H).partial (0,1))).sub ((drift H).mul (vertical H))).congr
  filter_upwards [FormSpeed.chain_local H] with q hh
  rw [rateX,hh.self_of_nhds,show rescale q.h (0,1) = (0,1) by apply Prod.ext <;> simp [rescale]]
  rfl

lemma row (H : Strip.Frame M) (i : Axis) : Jet (fun q => FormSpeed.row M q.h q.p i) := by
  fin_cases i
  · exact (Jet.time.mul (angular H)).neg
  · exact (Jet.time.mul (drift H)).neg
  exact Jet.const 1

lemma normal (H : Strip.Frame M) (i : Axis) : Jet (fun q => dZ M q.h q.p i) := by
  fin_cases i
  · exact (vertical H).neg
  · exact Jet.const 1
  exact Jet.const 0

lemma raw (hv : Calibrated v) (hd : Geometry d₁) (hD : Label d₁ D)
    (hm : PlaneModel v d₁ D M) (i j : Axis) :
    Jet (fun q => FormSpeed.raw v M i j q.h q.p) := by
  have H := Strip.frame hm.1
  have hn := ((normal H i).mul (normal H j)).sub
    (Jet.const (Strip.normal i * Strip.normal j))
  have ha := (((Jet.slide (xx_smooth H)).mul (row H i)).mul (row H j)).sub
    (Jet.const (M.ρ^2*tangent i*tangent j))
  have hv' := ((difference hv hd hD hm).mul (Jet.const (val i))).mul (Jet.const (val j))
  exact (hn.add ha).add hv'


end Corner.Peel
