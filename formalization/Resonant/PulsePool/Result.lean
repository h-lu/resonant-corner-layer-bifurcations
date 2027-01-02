module
public import Resonant.PulsePool.Surface

@[expose] public noncomputable section
namespace Corner.PulsePool
open Set Filter Topology Metric PulseEntry PulseFlat PulseBase PulseIter RefBuild PulseBatch
open PulseMatch Annulus Physical Outside
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 520000
variable {N n k i j l : ℕ} {d a e : Data N} {ν : Normal} {D E' K : Set (E N)}
  {x y : E N} {r s t h γ c b A B C : ℝ} {p : Pulses N} {g : Field N} {U : Family N}
  {Y : Set (Field N)} {e₀ : PulseFlat.Index}
variable (R : Book ν d p)

theorem Book.bounds (hv : Calibrated ν) (hd : Geometry d) :
    ReferenceBounds ν (wide p d) (fun _ => directions p d) R.refs R.jets R.η R.L.χb R.L.b :=
  ⟨R.common hv hd,R.residual hd,R.weights hd,R.potential hd,R.coefficients hd,R.expansion hd,
    R.composite hv hd⟩

theorem construct (hv : Calibrated ν) (hd : Geometry d) (hl : Label d D) :
    PulseRefs.Construct ν d D := by
  intro p U γ r Y hr hf ht
  obtain ⟨R⟩ := create hv hd hl hr hf ht
  exact ⟨R.refs,R.jets,R.η,R.L.χb,R.L.b,R.bounds hv hd⟩


end Corner.PulsePool
