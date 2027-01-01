module
public import Resonant.Cluster.Step
public import Resonant.Cluster.Change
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
variable {K : ι → Correction B k} {σ : ι → ℝ}
lemma delta_path (hk : Cost R false K) (hf : Cost R false F) (hs : Cost R false σ)
    (hr : Cost R false (fun i => (σ i)⁻¹)) {z : ι → ℝ → X B}
    (hz : Path R τ false n z)
    (ht : Tendsto (fun i => data β (σ i) (K i) (F i) (z i (τ i))) R.l (𝓝 0)) :
    Path R τ false n (fun i t => delta β (σ i) (K i) (F i) (z i t)) := by
  have hl := (Run.fixed (τ := τ) (n := n) (affine_cost hk)).app hz
  have hb := (Run.fixed (τ := τ) (n := n) (linear_cost hk hf)).app hz
  exact solution_path (quadratic_cost β hk) hs hr hl hb ht

lemma window_limit (hk : Cost R false K) (hf : Cost R false F)
    (hs : Cost R false (fun i => (σ i)⁻¹)) {z : ι × ℝ → X B}
    (hz : Cost (narrow R) true z)
    (ht : Tendsto (fun i => σ i • quadratic β (K i)) R.l (𝓝 0)) :
    ∀ᶠ p in atTop, Tendsto (fun i : ι × ℝ => data β (σ i.1) (K i.1) (F i.1) (z i))
      (boxes R p).l (𝓝 0) := by
  have hl := apply_right (narrowed (affine_cost hk)) hz
  have hb := (apply_right (narrowed (linear_cost hk hf)) hz).smul (narrowed hs)
  filter_upwards [to_window hl,to_window hb] with p h₁ h₂
  exact (h₁.prodMk_nhds (ht.comp (boxes_fst R p))).prodMk_nhds h₂


end Corner.Cluster
