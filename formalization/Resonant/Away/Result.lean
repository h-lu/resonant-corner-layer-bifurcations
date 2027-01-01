module
public import Resonant.Away.Assembly
public import Resonant.Reference.Result
public import Resonant.Concentration.Positive

/-! Theorem 5.1. The dyadic window estimate follows from the positive
crossing velocity and the multiplicity count for the reference. -/
public section
namespace Corner
open Set Filter MeasureTheory Topology
open scoped ContDiff Classical
set_option autoImplicit false
variable {N : ℕ}

theorem awayFromResonance (d : Data N) (hd : Geometry d) :
    StrongUpper d ∧ ∃ v : Normal, Calibrated v ∧ (∃ R, References v d R) ∧
      ∀ R, References v d R → GoodSet d R ∧ PowerTest d R := by
  exact Away.assemble hd (fun v hv => referenceExists v hv d hd)
    fun _ hv _ hD _ _ hu => Concentration.windows hd hv hD hu

end Corner
