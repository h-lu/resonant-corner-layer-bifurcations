module
public import Resonant.Cluster.JointFlat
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
variable {ι : Type} {R : Regime ι} {Λ δ : ι → ℝ}
    {V W Q : ι → X B} {F : ι → Frame B k} {M : ι → MatrixR k} {flat : Bool}
variable {l : ι → Levels k}
open Mixed Crossing
open RankOne (boxes boxes_fst boxes_small boxes_iff boxed narrow narrow_iff narrowed narrow_var shrink_fst inv_power)
open LogBounds (ref)
variable {L d : ℝ} {τ : ι → ℝ}
variable {mode : Bool} {S₀ : ι → Set ℝ} {T₀ : ι → ℝ → Frame B k} {D₀ : ι → ℝ → MatrixR k}
variable {P₀ : ι → ℝ → System B k} {ζ : ι → ComplexAmp k} {ξ₀ : ι → E k} {σ : ι → ℝ}
variable {L₀ P Q₀ : ℝ} {e₀ : ι → ℝ → Fin k → Field N} {Z₀ : ι → ℝ → ComplexAmp k → E N → ℂ}
    {Y₀ : ι → ChartData B k}
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {θ : ι → Y} {v₀ : ι → E N}
    {f₀ : ι → Y → X B} {g₀ : ι → Y × E N → ℝ}
    {A₀ : ChartData B k} {ζ₀ : ComplexAmp k} {b₀ : ℝ}
variable (C : Controlled β U c R τ S₀ mode δ T₀ D₀ d L L₀ Y₀)
include C

namespace Controlled

lemma across {κ : Type} (S : ι → Set κ) :
    Controlled β U c (RankOne.across R S) (τ ∘ Prod.fst) (S₀ ∘ Prod.fst) mode
      (δ ∘ Prod.fst) (T₀ ∘ Prod.fst) (D₀ ∘ Prod.fst) d L L₀ (Y₀ ∘ Prod.fst) :=
  let ht := RankOne.range_fst R S
  ⟨C.setting,C.patch.pull ht (fun _ => rfl),C.driven.pull ht (fun _ => rfl),
    C.traced.pull ht (fun _ => rfl),ht.eventually C.cover⟩

lemma column_path (hy : ∀ᶠ i in R.l, v₀ i ∈ B.d.closed) (l : Fin k) (n : ℕ) :
    Path R (fun i => (τ i,v₀ i)) false n (fun i p => (Y₀ i).basis p.1 l p.2) := by
  apply joint_at (C.patch.basis_fields C.setting n n l) hy
  filter_upwards [C.traced.near] with i hi
  filter_upwards [hi] with t ht
  have he := ht.column l
  rw [C.traced.sys] at he
  exact he

lemma value_path (hy : ∀ᶠ i in R.l, v₀ i ∈ B.d.closed) (n : ℕ) :
    Path R (fun i => (τ i,v₀ i)) true n (fun i p => (Y₀ i).chart.z p.1 0 p.2) := by
  apply joint_at (C.patch.flat_part C.setting C.driven.toScaled n n) hy
  filter_upwards [C.traced.near,R.pos] with i hi hp
  filter_upwards [hi] with t ht
  have he := ht.zero_rep (by positivity)
  rw [C.traced.sys,C.traced.scale] at he
  exact he

lemma tangent_path (hy : ∀ᶠ i in R.l, v₀ i ∈ B.d.closed) (n : ℕ) :
    Path R (fun i => (τ i,v₀ i)) true n (fun i => spatialD (Y₀ i)) := by
  apply Run.testOp
  · filter_upwards [C.traced.near,hy,R.pos] with i ht hx hp
    exact ht.self_of_nhds.spatialD_smooth (by positivity) hx
  intro v hv
  have h₁ := C.patch.flat_tangent C.setting C.driven.toScaled (hv.clm (amp k).up) n n
  apply joint_at h₁ hy
  filter_upwards [C.traced.near,R.pos] with i hi hp
  filter_upwards [hi] with t ht
  have he := ht.derivative_rep (by positivity) (v i)
  rw [C.traced.sys,C.traced.scale] at he
  exact he
end Controlled



lemma Controlled.flat_chart (n : ℕ) (K : ℝ) :
    ∀ᶠ i in R.l, ChartFlat B.d (Y₀ i).chart n (τ i) (R.h i ^ K) := by
  have H₁ := C.across (fun _ => B.d.closed)
  have hy : ∀ᶠ i in (RankOne.across R (fun _ => B.d.closed)).l, i.2 ∈ B.d.closed :=
    RankOne.over_iff.mpr (Eventually.of_forall fun _ _ hi => hi)
  have hv := (H₁.value_path hy n).iterated n le_rfl
  have ht := (H₁.tangent_path hy n).iterated n le_rfl
  exact RankOne.over_iff.mp ((hv K).and (ht K))

end Corner.Cluster
