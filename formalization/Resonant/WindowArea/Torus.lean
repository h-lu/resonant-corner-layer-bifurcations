module
public import Resonant.WindowArea.Angles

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

def ordinary (v : Normal) (ρ : ℝ) := 3*π*v.a/(16*ρ)
def generic (v : Normal) (ρ : ℝ) := 5*π*v.a/(8*ρ)

section
variable (F : WindowRate.Passage v Y L ψ d₃ U₃ f₃ A M θ p T C₀)
    (Λ : Scheme v Y L p) (ht : Y.toroidal = true)
include F Λ ht

lemma ordinary_count : many d₃ A M θ (ordinary v Y.ρ) := by
  have hv := F.calibration
  refine le_trans ?_ (budget Λ (rows Y F.smooth.1))
  rw [ordinary,← product hv F.smooth.1]
  apply full hv
  intro r hr t ht'
  have h := F.primary Λ ht (gen := false) (by simp) (spot hv F.smooth.1 ht hr ht')
    (mul_pos (positive hv hr) (sin_pos ht'))
  simpa using h

lemma generic_count (hi : Interaction v Y L ψ) (hf : SimpleFolds d₃) :
    many d₃ A M θ (generic v Y.ρ) := by
  have hv := F.calibration
  refine le_trans ?_ (budget Λ (rows Y F.smooth.1))
  rw [generic,← weighted hv F.smooth.1]
  have hx (r : ℝ) (hr : r ∈ ringRange v) (t : ℝ) (ht' : t ∈ Ioo 0 (π/2))
      (hs : Real.cos t ^ 2 ∈ outer) :
      4 * factor Y ≤ score Λ (rows Y F.smooth.1) d₃ A M θ (r*Real.cos t,r*Real.sin t) := by
    exact F.outer_score Λ ht hi hf (spot hv F.smooth.1 ht hr ht')
      (mul_pos (positive hv hr) (sin_pos ht')) (by rwa [fraction_eq hv (positive hv hr)])
  apply thirds hv
  · intro r hr t ht'
    exact hx r hr t ⟨ht'.1,by linarith [ht'.2,Real.pi_pos]⟩ (left_part ht')
  · intro r hr t ht'
    have hh : t ∈ Ioo 0 (π/2) := by constructor <;> linarith [ht'.1,ht'.2,Real.pi_pos]
    exact F.primary Λ ht (gen := true) (fun _ => hf)
      (spot hv F.smooth.1 ht hr hh) (mul_pos (positive hv hr) (sin_pos hh))
  intro r hr t ht'
  exact hx r hr t ⟨by linarith [ht'.1,Real.pi_pos],ht'.2⟩ (right_part ht')

end

theorem torus (hv : Calibrated v) (hd : Geometry d₃) (hr : Reference v d₃ d₃.surface U₃)
    (hm : ModelSmooth Y) (hw : Waves v Y L ψ) (hl : CentersLaw v Y L)
    (ht : Y.toroidal = true) (hs : SeparateDegrees v Y)
    (hi : Interaction v Y L ψ) (he : EndLaw v d₃ U₃ f₃ Y L ψ) :
    LowerBound d₃ (ordinary v Y.ρ) ∧ (SimpleFolds d₃ → LowerBound d₃ (generic v Y.ρ)) := by
  constructor
  · exact WindowRate.reduce hv hd hr hm hw hl (fun _ => hs) he
      (fun _ _ _ _ _ _ F Λ => ordinary_count F Λ ht)
  exact fun hf => WindowRate.reduce hv hd hr hm hw hl (fun _ => hs) he
    (fun _ _ _ _ _ _ F Λ => generic_count F Λ ht hi hf)

end Corner.WindowArea
