module
public import Resonant.Cluster.Origin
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
variable (C : Patch β U R τ S₀ mode δ T₀ D₀) (E₀ : Setting β U c)
    (H₀ : Scaled R τ (stream β U c mode R T₀ D₀) δ d)

lemma System.correction_zero (P : System B k) (s : ℝ) : P.zC s 0 = P.wave s 0 := by
  rw [zC,map_zero,sub_zero]

include C E₀ H₀
lemma Patch.flat_value (n j : ℕ) :
    Fields R τ true n j (fun i t => (field B).re (((stream β U c mode R T₀ D₀) i t).wave (R.h i ^ d) 0)) ∧
    Fields R τ true n j (fun i t => (field B).im (((stream β U c mode R T₀ D₀) i t).wave (R.h i ^ d) 0)) := by
  induction j with
  | zero =>
    exact ⟨((H₀.wave_zero n).clm (field B).re).spatial,((H₀.wave_zero n).clm (field B).im).spatial⟩
  | succ j ih =>
    have h₁ := ih.1.timesField ih.1.lower
    have h₂ := ih.2.timesField ih.2.lower
    have hr := (E₀.error_fields mode C.time n j).add (h₁.sub h₂)
    have hi := (ih.1.timesField ih.2.lower).smul (Run.const R τ n (2:ℝ))
    have hh : ∀ᶠ i in R.l, ∀ᶠ t in 𝓝 (τ i), ((stream β U c mode R T₀ D₀) i t).Good (R.h i ^ d) 0 :=
      H₀.origin.good_near.mono fun i h => (continuousAt_id.prodMk
        (continuousAt_const (y := (0:ComplexAmp k)))).eventually h
    constructor
    · apply (Patch.inverse_fields (ContinuousLinearMap.id ℝ ℝ) C E₀ hr).neg.congr
      filter_upwards [hh] with i hi
      filter_upwards [hi] with t ht
      have hx := ht.real_correction
      rw [System.correction_zero,sq,sq] at hx
      exact hx
    · apply (Patch.inverse_fields (ContinuousLinearMap.id ℝ ℝ) C E₀ hi).neg.congr
      filter_upwards [hh] with i hi
      filter_upwards [hi] with t ht
      have hx := ht.imag_correction
      rw [System.correction_zero] at hx
      exact hx


end Corner.Cluster
