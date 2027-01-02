module
public import Resonant.Cluster.Close
@[expose] public noncomputable section
namespace Corner.Cluster
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Nonlinear Folds Reduce
variable {N k n m : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u v w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k}
variable {β : Weight B}
variable {A : Spectrum β U h} {T : Frame B k} {D : MatrixR k}
open Away Isolate
variable {ι : Type} {R : Regime ι} {H Λ δ : ι → ℝ}
    {V W Q : ι → X B} {F : ι → Frame B k} {M : ι → MatrixR k} {flat : Bool}
variable {l : ι → Levels k}
open Mixed Crossing
open RankOne (boxes boxes_fst boxes_small boxes_iff boxed narrow narrow_iff narrowed narrow_var shrink_fst inv_power)
open LogBounds (ref)
variable {L d : ℝ} {τ : ι → ℝ}
variable {mode : Bool} {S₀ : ι → Set ℝ} {T₀ : ι → ℝ → Frame B k} {D₀ : ι → ℝ → MatrixR k}
variable {P₀ : ι → ℝ → System B k} {ζ : ι → ComplexAmp k} {ξ₀ : ι → E k} {σ : ι → ℝ}
variable {L₀ : ℝ} {κ : Type} {π : κ → ι} {R' : Regime κ}
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {θ : ι → Y} {j : ℕ} {f₀ g₀ : ι → Y → X B} {V₀ : ι → Y → E k} {A₀ : ι → Y → Frame B k}

def stream (β : Weight B) (U : Family N) (c : Line) (mode : Bool) (R : Regime ι)
    (T : ι → ℝ → Frame B k) (D : ι → ℝ → MatrixR k) :=
  fun i => flow β U c mode (R.h i) (T i) (D i)

def waves (P : ι → ℝ → System B k) (σ : ι → ℝ) (i : ι) (z : ℝ × ComplexAmp k) :=
  (P i z.1).wave (σ i) z.2

def parts (P : ι → ℝ → System B k) (σ : ι → ℝ) (i : ι) (z : ℝ × ComplexAmp k) :=
  (P i z.1).zC (σ i) z.2

def SplitFields (R : Regime ι) (θ : ι → Y) (n j : ℕ) (w : ι → Y → XC B) :=
  Fields R θ false n j (fun i z => (field B).re (w i z)) ∧
    Fields R θ false n j (fun i z => (field B).im (w i z))

namespace Patch
variable (C : Patch β U R τ S₀ mode δ T₀ D₀) (E : Setting β U c)
    (G : Approach R τ (stream β U c mode R T₀ D₀) σ ζ)
include C E G

lemma rise_parts (hw : SplitFields R (atPair τ ζ) n j
    (waves (stream β U c mode R T₀ D₀) σ)) :
    SplitFields R (atPair τ ζ) n (j+1) (parts (stream β U c mode R T₀ D₀) σ) := by
  let L₁ := ContinuousLinearMap.fst ℝ ℝ (ComplexAmp k)
  have hr := ((E.error_fields mode C.time n j).lower.fst (x := ζ)).add
    (hw.1.sqField.sub hw.2.sqField)
  have hi := (hw.1.timesField hw.2).smul (Run.const R (atPair τ ζ) n (2:ℝ))
  exact ⟨((inverse_fields L₁ C E hr).neg).congr (G.good_near.mono fun _ h =>
      h.mono fun _ hh => hh.real_correction),
    ((inverse_fields L₁ C E hi).neg).congr (G.good_near.mono fun _ h =>
      h.mono fun _ hh => hh.imag_correction)⟩

lemma full_wave (n j : ℕ) :
    SplitFields R (atPair τ ζ) n j (waves (stream β U c mode R T₀ D₀) σ) := by
  induction j with
  | zero => exact ⟨((G.wave n).clm (field B).re).spatial,((G.wave n).clm (field B).im).spatial⟩
  | succ j ih =>
    have hz := C.rise_parts E G ih
    have hf (A : ComplexAmp k →L[ℝ] Corner.E k) :=
      field_frame (A₀ := fun i (z : ℝ × ComplexAmp k) =>
        (stream β U c mode R T₀ D₀ i z.1).frame)
        (fun l => (C.basis_fields E n (j+1) l).fst (x := ζ)) ((G.variable_path n).clm A)
    exact ⟨((hf (amp k).re).add hz.1).congr (Eventually.of_forall fun _ =>
        Eventually.of_forall fun _ => System.real_decomposition ..),
      ((hf (amp k).im).add hz.2).congr (Eventually.of_forall fun _ =>
        Eventually.of_forall fun _ => System.imag_decomposition ..)⟩

lemma correction_fields (n j : ℕ) :
    SplitFields R (atPair τ ζ) n j (parts (stream β U c mode R T₀ D₀) σ) := by
  cases j with
  | zero => exact ⟨((G.correction n).clm (field B).re).spatial,
      ((G.correction n).clm (field B).im).spatial⟩
  | succ j => exact C.rise_parts E G (C.full_wave E G n j)
end Patch


end Corner.Cluster
