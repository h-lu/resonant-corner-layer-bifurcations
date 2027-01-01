module
public import Resonant.WindowArea.Torus

@[expose] public noncomputable section
namespace Corner.WindowArea
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {Y : Cylinder} {L : Levels} {ψ : Traveling}
    {N k n m j i M : ℕ} {a b c r s t C A B H p θ ε δ ρ η h x y D : ℝ}
    {d : Data N} {U : Family N} {f : Field N} {σ : Bool}
open Centers MeanWindow SingularPatch
open scoped ENNReal
open WindowGap
variable {ι X : Type} {I : Set ℝ} {V : ι → Set ℝ} {R : ℝ} {z : ℕ → ℕ → ℝ}
open WindowSum
variable {S : Scheme v Y L p} {T C₀ : ℝ} {gen : Bool} {K : Set ℝ}
open WindowRate
open scoped Real
variable {q : ℝ × ℝ → ℝ≥0∞} {w : ℝ≥0∞}
variable {d₃ : Data 3} {U₃ : Family 3} {f₃ : Field 3}
    {d₂ : Data 2} {U₂ : Family 2} {f₂ : Field 2}

def projected (v : Normal) (ρ : ℝ) := Real.sqrt v.a/(2*ρ)

lemma along (hv : Calibrated v) (hρ : 0 < Y.ρ)
    (hx : x ∈ ringRange v) : Spot v Y x 0 := by
  have hp := positive hv hx
  refine ⟨hρ,hp,le_rfl,.inr rfl,?_⟩
  simpa [ratioAt,radius,Real.sqrt_sq hp.le] using bounds hv hx

lemma row_cost (v : Normal) (hρ : 0 < Y.ρ) :
    (∫⁻ _ in ringRange v, factor Y) = ENNReal.ofReal (projected v Y.ρ) := by
  rw [setLIntegral_const,ringRange,Real.volume_Ioo,
    factor,← ENNReal.ofReal_inv_of_pos hρ,← ENNReal.ofReal_mul (by positivity),projected]
  congr 1
  ring

lemma linear_count (F : WindowRate.Passage v Y L ψ d₂ U₂ f₂ A M θ p T C₀)
    (Λ : Scheme v Y L p) (ht : Y.toroidal = false) : many d₂ A M θ (projected v Y.ρ) := by
  have hv := F.calibration
  refine le_trans ?_ (budget Λ (row Y F.smooth.1))
  rw [← row_cost v F.smooth.1]
  apply le_trans _ (lintegral_mono_set (subset_univ (ringRange v)) |>.trans_eq
    (by rw [setLIntegral_univ]))
  exact setLIntegral_mono' measurableSet_Ioo (fun _ hx => F.plane Λ ht (along hv F.smooth.1 hx))

theorem curve (hv : Calibrated v) (hd : Geometry d₂) (hr : Reference v d₂ d₂.surface U₂)
    (hm : ModelSmooth Y) (hw : Waves v Y L ψ) (hl : CentersLaw v Y L)
    (ht : Y.toroidal = false) (he : EndLaw v d₂ U₂ f₂ Y L ψ) :
    LowerBound d₂ (projected v Y.ρ) :=
  WindowRate.reduce hv hd hr hm hw hl (fun h => by simp [ht] at h) he
    (fun _ _ _ _ _ _ F Λ => linear_count F Λ ht)

end Corner.WindowArea
