module
public import Resonant.RankOne.Sequence
public import Resonant.Isolate.Physical

@[expose] public noncomputable section
namespace Corner.RankOne
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 380000
variable {N : ℕ} {d : Data N} {y : E N} {r C h : ℝ}
open Physical Nonlinear Folds Reduce Crossing Away Isolate
variable {B : Base N} {f g φ ψ : Field N} {u v w p q z : X B} {U F : Family N}
    {a b c k t ε s x : ℝ} {i j n : ℕ}
variable {ι : Type} {R : Regime ι} {H : ℕ → ℝ} {τ : ι → ℝ} {L A₀ : ℝ}
   {I : ι → ℕ} {V₁ P₁ Q₁ W₁ : ι → X B} {α β κ : ι → ℝ} {flat : Bool}
variable {D T m : ℝ} {V : Normal} {Ω : Set (E N)} {M : ℕ} {θ : ℝ}


theorem prepare (B : Base N) (hv : Calibrated V) (hD : Label B.d Ω)
    (hu : Reference V B.d Ω U) (hi : Isolated B.d U H L A₀ 1) :
    ∃ c J, Prepared B U H J L A₀ c := by
  obtain ⟨c,hc,J,hj,h⟩ := physical_bands B hv hD hu hi
  exact ⟨c,J,hi.1,hc,hu.1,hu.2.2.1,hu.2.1,hj,h⟩

theorem physical_rectangles (B : Base N) (hv : Calibrated V) (hD : Label B.d Ω)
    (hu : Reference V B.d Ω U) (hi : Isolated B.d U H L A₀ 1) :
    ∃ c J, Prepared B U H J L A₀ c ∧
      ∀ᶠ D : ℝ in atTop, Scaled B U hi.1 J D ∧
        ∀ᶠ T : ℝ in atTop, ∀ᶠ p : ℝ in atTop, ∀ᶠ j in atTop,
          ∃ F W, Rectangle B U (H j) (J j) L A₀ c D T p F W := by
  obtain ⟨c,J,hp⟩ := prepare B hv hD hu hi
  exact ⟨c,J,hp,hp.scales.mono fun _ h => ⟨h,hp.rectangles h⟩⟩

end Corner.RankOne
