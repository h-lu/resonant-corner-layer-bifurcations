module
public import Resonant.Gauge.Directional

@[expose] public noncomputable section
namespace Corner.Gauge
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Outside RefBuild Mobile Shore Sample NormalODE
variable {ι κ X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {x : X} {f : X → Y} {g : Y → Z} {a : ι → X} {F : ι → X → Y}
  {G : ι → Y → Z} {H : ι → X → Z} {w : ι → ℝ} {i j k n : ℕ} {C D : ℝ}


/-- The weight is fixed when the argument of the map varies. -/
structure Weighted (w : ι → ℝ) (a : ι → X) (F : ι → X → Y) : Prop where
  pos : ∀ i, 0 < w i
  smooth : ∀ i, ContDiffAt ℝ ∞ (F i) (a i)
  bound : ∀ k, ∃ C > 0, ∀ i, ‖iteratedFDeriv ℝ k (F i) (a i)‖ ≤ C * w i

namespace Weighted
variable {v : ι → ℝ} {B : ι → X → Y}

lemma value (h : Weighted w a F) : ∃ C > 0, ∀ i, ‖F i (a i)‖ ≤ C*w i := by
  simpa only [norm_iteratedFDeriv_zero] using h.bound 0

lemma unit (h : Tame a F) : Weighted 1 a F :=
  ⟨fun _ => one_pos,h.smooth,fun k => by simpa using h.bound k⟩

lemma congr (h : Weighted w a F) (he : ∀ i, B i =ᶠ[𝓝 (a i)] F i) : Weighted w a B := by
  refine ⟨h.pos,fun i => (h.smooth i).congr_of_eventuallyEq (he i),fun k => ?_⟩
  obtain ⟨C,hC,hc⟩ := h.bound k
  exact ⟨C,hC,fun i => ((he i).iteratedFDeriv ℝ k).eq_of_nhds ▸ hc i⟩

lemma mono (h : Weighted w a F) (hw : ∀ i, w i ≤ v i) : Weighted v a F := by
  refine ⟨fun i => (h.pos i).trans_le (hw i),h.smooth,fun k => ?_⟩
  obtain ⟨C,hC,hc⟩ := h.bound k
  exact ⟨C,hC,fun i => (hc i).trans (mul_le_mul_of_nonneg_left (hw i) hC.le)⟩

lemma reindex (h : Weighted w a F) (σ : κ → ι) : Weighted (w ∘ σ) (a ∘ σ) (F ∘ σ) := by
  refine ⟨fun _ => h.pos _,fun _ => h.smooth _,fun k => ?_⟩
  obtain ⟨C,hC,hc⟩ := h.bound k
  exact ⟨C,hC,fun _ => hc _⟩

lemma normed (h : Weighted w a F) : Tame a (fun i => (w i)⁻¹ • F i) := by
  refine ⟨fun i => contDiffAt_const.smul (h.smooth i),fun k => ?_⟩
  obtain ⟨C,hC,hc⟩ := h.bound k
  refine ⟨C,hC,fun i => ?_⟩
  rw [iteratedFDeriv_const_smul_apply ((h.smooth i).of_le (by simp)),
    norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (h.pos i)),inv_mul_le_iff₀ (h.pos i),
    mul_comm]
  exact hc i

lemma scale (h : Tame a F) (hw : ∀ i, 0 < w i) : Weighted w a (fun i => w i • F i) := by
  refine ⟨hw,fun i => contDiffAt_const.smul (h.smooth i),fun k => ?_⟩
  obtain ⟨C,hC,hc⟩ := h.bound k
  refine ⟨C,hC,fun i => ?_⟩
  rw [iteratedFDeriv_const_smul_apply ((h.smooth i).of_le (by simp)),
    norm_smul,Real.norm_eq_abs,abs_of_pos (hw i),mul_comm C]
  exact mul_le_mul_of_nonneg_left (hc i) (hw i).le

lemma restore (hw : ∀ i, 0 < w i) (h : Tame a (fun i => (w i)⁻¹ • F i)) :
    Weighted w a F := by
  have ht := scale h hw
  simp only [smul_inv_smul₀ (hw _).ne'] at ht
  exact ht

lemma comp (hg : Weighted w (fun i => F i (a i)) G) (h : Tame a F) :
    Weighted w a (fun i => G i ∘ F i) :=
  restore hg.pos (hg.normed.comp h)

lemma diff (h : Weighted w a F) : Weighted w a (fun i => fderiv ℝ (F i)) := by
  refine ⟨h.pos,fun i => (h.smooth i).fderiv_right (by simp),fun k => ?_⟩
  simpa only [norm_iteratedFDeriv_fderiv] using h.bound (k+1)

lemma eval (h : Weighted w a F) (e : X) :
    Weighted w a (fun i z => fderiv ℝ (F i) z e) := by
  refine ⟨h.pos,fun i => ((h.smooth i).fderiv_right (by simp)).clm_apply contDiffAt_const,
    fun k => ?_⟩
  obtain ⟨C,hC,hc⟩ := h.diff.bound k
  refine ⟨‖e‖*C+1,by positivity,fun i => ?_⟩
  refine (norm_iteratedFDeriv_clm_apply_const (c := e) (h.diff.smooth i) (by simp)).trans ?_
  rw [add_mul,mul_assoc]
  exact (mul_le_mul_of_nonneg_left (hc i) (norm_nonneg _)).trans
    (le_add_of_nonneg_right (by simpa using (h.pos i).le))

lemma plus [FiniteDimensional ℝ Y] (h : Weighted w a F) (h' : Weighted w a B) :
    Weighted w a (F+B) := by
  refine restore h.pos ?_
  simp only [Pi.add_apply,smul_add]
  exact h.normed.plus h'.normed

lemma mul {F B : ι → X → ℝ} (h : Weighted w a F) (h' : Weighted v a B) :
    Weighted (w*v) a (F*B) := by
  refine restore (fun i => mul_pos (h.pos i) (h'.pos i)) ?_
  refine (h.normed.mul h'.normed).congr fun _ => .of_forall fun _ => ?_
  simp only [Pi.smul_apply,Pi.mul_apply,smul_eq_mul,mul_inv]
  ring

end Weighted


end Corner.Gauge
