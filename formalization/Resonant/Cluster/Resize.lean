module
public import Resonant.Cluster.WavePath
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

def rescaled (R : Regime ι) (d : ℝ) (P : ι → ℝ → System B k) (τ : ι → ℝ) (i : ι) :=
  (R.h i ^ d)⁻¹ • (P i (τ i)).liftC

structure Scaled (R : Regime ι) (τ : ι → ℝ) (P : ι → ℝ → System B k)
    (δ : ι → ℝ) (d : ℝ) : Prop where
  paths : Paths R τ P
  time : Cost R false τ
  gap : ∀ᶠ i in R.l, 0 < δ i
  kernel : Tendsto (fun i => R.h i ^ d • (P i (τ i)).kernel) R.l (𝓝 0)
  inverse : Tendsto (fun i => R.h i ^ d • (P i (τ i)).inv) R.l (𝓝 0)
  margin : Tendsto (fun i => R.h i ^ d * (δ i)⁻¹) R.l (𝓝 0)

structure Driven (R : Regime ι) (τ : ι → ℝ) (P : ι → ℝ → System B k)
    (δ : ι → ℝ) (d L : ℝ) : Prop extends Scaled R τ P δ d where
  synth : Tendsto (fun i => R.h i ^ L • rescaled R d P τ i) R.l (𝓝 0)

lemma time_cost (ht : Tendsto τ R.l (𝓝 0)) : Cost R false τ :=
  Cost.of_le (Rate.const R zero_le_one)
    (ht.norm.eventually (Iic_mem_nhds (by simp)))

lemma Patch.scales (C : Patch β U R τ S₀ mode δ T₀ D₀) (E : Setting β U c) :
    ∀ᶠ d : ℝ in atTop, Scaled R τ
      (fun i => flow β U c mode (R.h i) (T₀ i) (D₀ i)) δ d := by
  have hf := C.flows E
  filter_upwards [eventually_scaled (hf.kernel 0).val,eventually_scaled (hf.inv 0).val,
    eventually_scaled C.loss] with d hk hi hδ
  exact ⟨hf,time_cost C.time,C.near.mono fun _ hi => Selected.margin hi.self_of_nhds,hk,hi,hδ⟩

lemma Scaled.drives (C : Scaled R τ P₀ δ d) :
    ∀ᶠ L : ℝ in atTop, Driven R τ P₀ δ d L :=
  (eventually_scaled (((C.paths.liftC 0).val).smul (inv_power R d))).mono fun _ hi => ⟨C,hi⟩

lemma Driven.pull (C : Driven R τ P₀ δ d L) (ht : Tendsto π R'.l R.l)
    (he : ∀ i, R'.h i = R.h (π i)) :
    Driven R' (τ ∘ π) (P₀ ∘ π) (δ ∘ π) d L := by
  refine ⟨⟨C.paths.pull ht he,RankOne.pull (σ := π) (u := τ) C.time ht he,ht.eventually C.gap,?_,?_,?_⟩,?_⟩
  · simpa only [Function.comp_def,he] using C.kernel.comp ht
  · simpa only [Function.comp_def,he] using C.inverse.comp ht
  · simpa only [Function.comp_def,he] using C.margin.comp ht
  · simpa only [Function.comp_def,he,rescaled] using C.synth.comp ht


end Corner.Cluster
