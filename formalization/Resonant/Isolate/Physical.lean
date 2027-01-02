module
public import Resonant.Isolate.Sequence
public import Resonant.Concentration.Positive

@[expose] public noncomputable section
namespace Corner.Isolate
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open Physical Nonlinear Folds Reduce Crossing
variable {B : Base N} {f g φ ψ : Field N} {u v w p q : X B} {U F : Family N}
    {a b c k t ε : ℝ} {i j n : ℕ} {b₀ : Line} {V₀ : ℝ → X B}
open Away
variable {ι : Type} {R : Regime ι} {H : ℕ → ℝ} {τ : ι → ℝ} {L A₀ : ℝ}
   {I : ι → ℕ} {z z' f₀ g₀ : ι → X B} {α β : ι → ℝ}
open Up
variable {O : Opens ℝ} {K : Set ℝ}

/-- The uniform physical spectral input to the rank-one graph. -/
theorem physical_bands (B : Base N) {v : Normal} {D : Set (E N)} (hv : Calibrated v)
    (hD : Label B.d D) (hu : Reference v B.d D U) (hi : Isolated B.d U H L A₀ 1) :
    ∃ c > 0, ∃ I : ℕ → ℕ, SeqFlat H (fun i => value B U (H i) (I i) 0) ∧
      ∀ᶠ p : ℝ in atTop, ∃ ψ : ℕ → Family N,
        ∀ᶠ i in atTop, SpectralBand B U (H i) (I i) L A₀ p c (ψ i) := by
  obtain ⟨c,hc,I,h₀,hp⟩ := spectral_bands B hu.1 hu.2.2.1
    (Concentration.positive B.ok hv hD hu) hi
  refine ⟨c,hc,I,h₀,?_⟩
  filter_upwards [hp] with p he
  let R := fun i => SpectralBand B U (H i) (I i) L A₀ p c
  refine ⟨fun i => if hx : ∃ ψ, R i ψ then hx.choose else 0,?_⟩
  filter_upwards [he] with i hi
  rw [dite_eq_left hi]
  exact hi.choose_spec

end Corner.Isolate
