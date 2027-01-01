module
public import Resonant.Cluster.OperatorPath
public import Resonant.Cluster.FullC
public import Resonant.Mixed.Sampling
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

def flow (β : Weight B) (U : Family N) (c : Line) (mode : Bool) (h : ℝ)
    (T : ℝ → Frame B k) (D : ℝ → MatrixR k) (t : ℝ) : System B k :=
  let b := tick mode h t
  system β b (ref B U b) (T t) (D t) (factor c mode h t) (RankOne.err B U b)

structure Paths (R : Regime ι) (τ : ι → ℝ) (P : ι → ℝ → System B k) : Prop where
  frame : ∀ n, Path R τ false n (fun i t => (P i t).frame)
  block : ∀ n, Path R τ false n (fun i t => (P i t).block)
  reader : ∀ n, Path R τ false n (fun i t => (P i t).reader)
  inv : ∀ n, Path R τ false n (fun i t => (P i t).inv)
  error : ∀ n, Path R τ true n (fun i t => (P i t).error)

namespace Patch
variable (C : Patch β U R τ S₀ mode δ T₀ D₀)
include C

lemma pull {ν : Type} {R' : Regime ν} {σ : ν → ι}
    (ht : Tendsto σ R'.l R.l) (he : ∀ i, R'.h i = R.h (σ i)) :
    Patch β U R' (τ ∘ σ) (S₀ ∘ σ) mode (δ ∘ σ) (T₀ ∘ σ) (D₀ ∘ σ) := by
  refine ⟨C.time.comp ht,?_,fun n => (C.frame n).pull ht he,
    fun n => (C.block n).pull ht he,RankOne.pull (σ := σ) (u := fun i => (δ i)⁻¹) C.loss ht he⟩
  filter_upwards [ht.eventually C.near] with i hi
  rw [he]
  exact hi

variable (E : Setting β U c)
include E

lemma take_path (n : ℕ) : Path R τ false n
    (fun i t => take β (T₀ i t) (factor c mode (R.h i) t)) :=
  (C.get_path n).smul (E.factor_path mode C.time n).1

lemma flows :
    Paths R τ (fun i => flow β U c mode (R.h i) (T₀ i) (D₀ i)) :=
  ⟨fun n => (C.frame n).smul (E.factor_path mode C.time n).2,C.block,
    fun n => comp_path (C.take_path E n) (Run.const R τ n (ContinuousLinearMap.mul ℝ (X B) β.square)),
    C.right_path E,fun n => (E.error_fields mode C.time n 0).base⟩

lemma system_near :
    ∀ᶠ i in R.l, ∀ᶠ t in 𝓝 (τ i),
      let h := tick mode (R.h i) t
      AtSystem β U c h (ref B U h) (RankOne.err B U h) (S₀ i) (T₀ i t) (D₀ i t)
        (δ i) (factor c mode (R.h i) t) (flow β U c mode (R.h i) (T₀ i) (D₀ i) t) := by
  filter_upwards [C.near,E.near_tick mode C.time] with i h₁ h₂
  filter_upwards [h₁,h₂] with t hs ht
  exact ⟨hs,Real.sq_sqrt ht.2.le,(Real.sqrt_pos.mpr ht.2).ne',ht.1.field,LogBounds.ref_real ht.1,
    RankOne.res_real ht.1,rfl⟩
end Patch


end Corner.Cluster
