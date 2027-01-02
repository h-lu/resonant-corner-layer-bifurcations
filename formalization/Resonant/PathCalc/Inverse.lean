module
public import Resonant.PathCalc.Primitive

@[expose] public noncomputable section
namespace Corner.PathCalc
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 440000
variable {T X Y Z : Type} [TopologicalSpace T] [CompactSpace T]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] {f : X → Y} {n m : ℕ}

variable [CompleteSpace X] [CompleteSpace Y] {x : X}

theorem inverse (hf : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ f z)
    (hi : (fderiv ℝ f x).IsInvertible) :
    ∃ G : Y → X, (∀ᶠ z in 𝓝 x, G (f z) = z) ∧
      ∀ᶠ w in 𝓝 (f x), f (G w) = w ∧ ContDiffAt ℝ ∞ G w := by
  have hr : ContDiffAt ℝ ∞ f x := hf.self_of_nhds
  have hn : (∞:ℕ∞ω) ≠ 0 := by simp
  have hh := (hr.fderiv_right (m := ∞) (by simp)).continuousAt.eventually hi.eventually_nhds
  obtain ⟨e,he⟩ := hi
  have hd : HasFDerivAt f (e : X →L[ℝ] Y) x := he.symm ▸
    (hr.differentiableAt hn).hasFDerivAt
  let F := hr.toOpenPartialHomeomorph f hd hn
  have hx : f x ∈ F.target := hr.image_mem_toOpenPartialHomeomorph_target hd hn
  have ht : Tendsto F.symm (𝓝 (f x)) (𝓝 x) := by
    simpa only [show F.symm (f x) = x from F.left_inv (hr.mem_toOpenPartialHomeomorph_source hd hn)]
      using (F.continuousAt_symm hx).tendsto
  refine ⟨F.symm,(hr.hasStrictFDerivAt hd hn).eventually_left_inverse,?_⟩
  filter_upwards [F.open_target.mem_nhds hx,ht.eventually hf,ht.eventually hh]
    with w hw hr' hi'
  obtain ⟨e',he'⟩ := hi'
  refine ⟨F.right_inv hw,F.contDiffAt_symm (f₀' := e') hw ?_ hr'⟩
  exact he'.symm ▸ (hr'.differentiableAt hn).hasFDerivAt

end Corner.PathCalc
