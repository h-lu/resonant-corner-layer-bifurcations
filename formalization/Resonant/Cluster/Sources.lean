module
public import Resonant.Cluster.Factor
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

lemma tick_path (mode : Bool) (ht : Tendsto τ R.l (𝓝 0)) (n : ℕ) :
    Path R τ false n (fun i => tick mode (R.h i)) :=
  switch mode id ht n (fun h => Run.clock h n)

lemma inverse_tick (mode : Bool) (ht : Tendsto τ R.l (𝓝 0)) (n : ℕ) :
    Path R τ false n (fun i t => (tick mode (R.h i) t ^ 2)⁻¹) := by
  simp only [← inv_pow]
  exact (switch mode (fun x => x⁻¹) ht n (P := Cost R false) (fun h => Run.inv_clock h n)).pow 2

namespace Setting
variable (E : Setting β U c)
include E

lemma near_tick (mode : Bool) (ht : Tendsto τ R.l (𝓝 0)) :
    ∀ᶠ i in R.l, ∀ᶠ t in 𝓝 (τ i), At B U (tick mode (R.h i) t) ∧ 0 < c (tick mode (R.h i) t) := by
  obtain ⟨ε,hε,hg⟩ := interval B E.smooth
  apply tick_near (P := fun h => At B U h ∧ 0 < c h) mode ht
  filter_upwards [Ioo_mem_nhdsGT hε,E.weight.2.2.1] with h hi hc
  exact ⟨hg h hi,hc.1⟩

lemma error_fields (mode : Bool) (ht : Tendsto τ R.l (𝓝 0)) (n j : ℕ) :
    Fields R τ true n j (fun i t => RankOne.err B U (tick mode (R.h i) t)) :=
  switch mode (RankOne.err B U) ht n (fun h => E.err h n j)

lemma fields (mode : Bool) (ht : Tendsto τ R.l (𝓝 0)) (n j : ℕ) :
    Fields R τ false n j (fun i t => pot (tick mode (R.h i) t ^ 3)
      (ref B U (tick mode (R.h i) t))) := by
  apply Run.congr (switch mode (potential B U) ht n (fun h => E.pot_path h n j))
  exact (E.near_tick mode ht).mono fun _ hi => hi.mono fun _ hj => pot_eq hj.1
end Setting

def clockRef (B : Base N) (U : Family N) (mode : Bool) (h t : ℝ) :=
  ref B U (tick mode h t)

lemma Patch.regular (C : Patch β U R τ S₀ mode δ T₀ D₀) (E : Setting β U c) :
    Regular β R (fun i => tick mode (R.h i) (τ i)) (fun i => clockRef B U mode (R.h i) (τ i))
      (fun i => T₀ i (τ i)) (fun i => D₀ i (τ i)) (fun _ => 0) δ :=
  ⟨C.near.mono fun _ hi => Selected.gap hi.self_of_nhds,
    ⟨((tick_path mode C.time 0).pow 2).val,(inverse_tick mode C.time 0).val,
      (E.fields mode C.time 0 0).base.val⟩,(C.frame 0).val,(C.block 0).val,Cost.const _ _,C.loss⟩


end Corner.Cluster
