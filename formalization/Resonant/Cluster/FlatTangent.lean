module
public import Resonant.Cluster.AmplitudeDerivative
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

lemma Approach.at_zero {P : ι → ℝ → System B k}
    (h : Approach R τ P σ (fun _ => 0)) :
    ∀ᶠ i in R.l, ∀ᶠ t in 𝓝 (τ i), ∀ᶠ ζ in 𝓝 0, (P i t).Good (σ i) ζ := by
  filter_upwards [h.good_near] with i hi
  have hc : ContinuousAt (fun t => (t,(0:ComplexAmp k))) (τ i) := by fun_prop
  filter_upwards [hc.eventually (eventually_eventually_nhds.mpr hi)] with t ht
  exact (continuousAt_const.prodMk continuousAt_id).eventually ht

include C E₀ H₀

lemma Patch.flat_tangent (hv : Cost R false ζ) (n j : ℕ) :
    Fields R τ true n j (fun i t => dz (stream β U c mode R T₀ D₀ i t) (R.h i ^ d) (ζ i)) := by
  have hw := C.full_wave E₀ H₀.origin (n+1) j
  have h₁ := partial_field hw.1 hv
  have h₂ := partial_field hw.2 hv
  have he := C.flat_value E₀ H₀ n j
  have hu := (twice_fields he.1 h₁).sub (twice_fields he.2 h₂)
  have hh := (Patch.inverse_fields (ContinuousLinearMap.id ℝ ℝ) C E₀ hu).neg
  apply (hh.change (P' := Jets R true j) (fun h => h.down)).congr
  filter_upwards [H₀.origin.at_zero] with i hi
  exact hi.mono fun _ ht => dz_eq ht _

lemma Patch.flat_part (n j : ℕ) :
    Fields R τ true n j
      (fun i t => (field B).re (parts (stream β U c mode R T₀ D₀) (radius R d) i (t,0))) := by
  simp only [parts,System.correction_zero]
  exact (C.flat_value E₀ H₀ n j).1


end Corner.Cluster
