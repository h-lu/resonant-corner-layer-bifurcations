module
public import Resonant.Away.Windows
public import Resonant.Outside.Stable

@[expose] public noncomputable section
namespace Corner.Away
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
variable {U : Family N} {D' : Set (E N)} {a L' : ℝ} {V₀ : Normal}
variable {M : ℕ} {θ : ℝ} {P' : Set (E N) → Family N}


/-- The two outstanding inputs for Theorem 5.1 are displayed separately.
Only the dyadic bound, not the other clauses of Speed, is used here. -/
theorem assemble (hd : Geometry d)
    (href : ∀ v, Calibrated v → ∃ R, References v d R)
    (hwin : ∀ v, Calibrated v → ∀ D, Label d D → D.Nonempty →
      ∀ U, Reference v d D U → WindowBound d U) :
    StrongUpper d ∧ ∃ v : Normal, Calibrated v ∧ (∃ R, References v d R) ∧
      ∀ R, References v d R → GoodSet d R ∧ PowerTest d R := by
  obtain ⟨v,hv⟩ := normalProfiles
  exact ⟨Outside.strong_upper hd,v,hv.1,href v hv.1,fun R hr =>
    conclusions hd hv.1 hr fun D hD hn => hwin v hv.1 D hD hn (R D) (hr D hD)⟩

end Corner.Away
