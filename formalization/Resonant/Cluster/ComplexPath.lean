module
public import Resonant.Cluster.Flow
public import Resonant.Cluster.PolynomialSize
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

lemma c_apply {Y V₁ V₂ : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup V₁] [NormedSpace ℂ V₁] [NormedSpace ℝ V₁] [IsScalarTower ℝ ℂ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℂ V₂] [NormedSpace ℝ V₂] [IsScalarTower ℝ ℂ V₂]
    {x : ι → Y} {A : ι → Y → V₁ →L[ℂ] V₂} {u : ι → Y → V₁}
    (ha : Path R x false n A) (hu : Path R x flat n u) :
    Path R x flat n (fun i t => A i t (u i t)) :=
  (ha.clm (W := V₁ →L[ℝ] V₂)
    (ContinuousLinearMap.restrictScalarsIsometry ℂ V₁ V₂ ℝ ℝ).toContinuousLinearMap).app hu

namespace Paths
variable (C : Paths R τ P₀)
include C

lemma liftC (n : ℕ) : Path R τ false n (fun i t => (P₀ i t).liftC) :=
  (C.frame n).clm (W := FrameC B k) ((amp k).extendL (field B))

lemma kernel (n : ℕ) : Path R τ false n (fun i t => (P₀ i t).kernel) :=
  (C.inv n).clm (W := OpC B) ((field B).extendL (field B))

lemma matrix (n : ℕ) : Path R τ false n (fun i t => (P₀ i t).matrix) :=
  (C.block n).clm (W := MatrixC k) ((amp k).extendL (amp k))

lemma extract (n : ℕ) : Path R τ false n (fun i t => (P₀ i t).extract) :=
  (C.reader n).clm (W := XC B →L[ℂ] ComplexAmp k) ((field B).extendL (amp k))

lemma errorC (n : ℕ) : Path R τ true n (fun i t => (field B).up (P₀ i t).error) :=
  (C.error n).clm (field B).up

lemma force (n : ℕ) :
    Path R τ true n (fun i t => (P₀ i t).kernel ((field B).up (P₀ i t).error)) :=
  c_apply (C.kernel n) (C.errorC n)

lemma pull {ν : Type} {R' : Regime ν} {π : ν → ι}
    (ht : Tendsto π R'.l R.l) (he : ∀ i, R'.h i = R.h (π i)) :
    Paths R' (τ ∘ π) (P₀ ∘ π) :=
  ⟨fun n => (C.frame n).pull ht he,fun n => (C.block n).pull ht he,
    fun n => (C.reader n).pull ht he,fun n => (C.inv n).pull ht he,
    fun n => (C.error n).pull ht he⟩
end Paths


end Corner.Cluster
