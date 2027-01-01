module
public import Resonant.Control.Cubic

@[expose] public noncomputable section
namespace Corner.Control
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 420000
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {F G : Controls → X} {A : Controls → X →L[ℝ] Y} {U : Controls → Y}
  {a b c C K L h : ℝ} {H : ℕ → ℝ} {n i : ℕ}
  {f g : ℕ → Controls → X} {u : ℕ → Controls → Y} {T : ℕ → Controls → X →L[ℝ] Y}
open Directional
variable {t r x y p q : ℝ} {I : Set ℝ} {m : ℝ → Line}
  {P : ℕ → Controls → Line} {hh : Down H}

lemma at_limit {g : Line} (hg : HasDerivAt g b 0)
    (he : ∀ᶠ a in 𝓝 (0:ℝ), ‖g a - g 0‖ ≤ C*|a|) : ‖b‖ ≤ C := by
  apply le_of_tendsto hg.tendsto_slope_zero.norm
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,eventually_mem_nhdsWithin] with a ha hn
  have hn' : a ≠ 0 := hn
  rw [zero_add,norm_smul,norm_inv,Real.norm_eq_abs,inv_mul_le_iff₀ (abs_pos.mpr hn'),mul_comm]
  exact ha

lemma difference (hi : Convex ℝ I) (hx : x ∈ I) (hy : y ∈ I)
    (hr : ∀ᶠ a in 𝓝 (0:ℝ), ∀ t ∈ I, DifferentiableAt ℝ (m a) t)
    (hf : FirstBound I m K) (hg : FirstBound I (fun a => deriv (m a)) C) :
    let D := (1+C)*‖x-y‖
    ‖m 0 x - m 0 y‖ ≤ D ∧ ∃ v, HasDerivAt (fun a => m a x - m a y) v 0 ∧ ‖v‖ ≤ D := by
  obtain ⟨u,hu,_⟩ := hf
  obtain ⟨v,hv,hb⟩ := hg
  have hs := hr.self_of_nhds
  have hd := (hu.1 x hx).sub (hu.1 y hy)
  refine ⟨hi.norm_image_sub_le_of_norm_deriv_le hs
    (fun z hz => (hb z hz).1.trans (le_add_of_nonneg_left one_pos.le)) hy hx,
    _,hd,at_limit hd ?_⟩
  filter_upwards [hr,Directional.increment hv (fun z hz => (hb z hz).2)] with a ha he
  have ht : ∀ z ∈ I, DifferentiableAt ℝ (m a - m 0) z :=
    fun z hz => (ha z hz).sub (hs z hz)
  have hk : ∀ z ∈ I, ‖deriv (m a - m 0) z‖ ≤ (1+C)*|a| := by
    intro z hz
    rw [deriv_sub (ha z hz) (hs z hz)]
    exact he z hz
  simpa only [Pi.sub_apply,sub_sub_sub_comm (m a x) (m 0 x),mul_right_comm (1+C) |a|] using
    hi.norm_image_sub_le_of_norm_deriv_le ht hk hy hx


end Corner.Control
