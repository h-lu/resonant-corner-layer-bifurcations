module
public import Resonant.NormalODE.Square

@[expose] public noncomputable section
namespace Corner.NormalODE
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {O K : Set X} {x y e : X} {F G U : X → Line} {σ t s : ℝ}
    {m n : ℤ} {i j k l : ℕ} {p q : X → ℝ} {u f V : Line}


section
variable {ι : Type} [CompleteSpace X]

/-- Uniform boundedness turns estimates in each fixed direction
into one estimate in operator norm. -/
lemma weighted_op {v : ι → ℝ} (hv : ∀ i, 0 < v i) (A : ι → X →L[ℝ] Y)
    (h : ∀ e : X, ∃ C, ∀ i, ‖A i e‖ ≤ C * v i) :
    ∃ C > 0, ∀ i, ‖A i‖ ≤ C * v i := by
  let B := fun i => (v i)⁻¹ • A i
  have hb (e : X) : ∃ C, ∀ i, ‖B i e‖ ≤ C := by
    obtain ⟨C,hC⟩ := h e
    refine ⟨C,fun i => ?_⟩
    rw [show B i e = (v i)⁻¹ • A i e from rfl,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (hv i)),inv_mul_le_iff₀ (hv i),mul_comm]
    exact hC i
  obtain ⟨C,hC⟩ := banach_steinhaus hb
  refine ⟨|C|+1,by positivity,fun i => ?_⟩
  have hi := (hC i).trans (show C ≤ |C|+1 by linarith [le_abs_self C])
  rwa [show B i = (v i)⁻¹ • A i from rfl,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (hv i)),inv_mul_le_iff₀ (hv i),mul_comm] at hi

lemma Bound.first (h : Bound O m F) (hk : K ⊆ O) (hc : IsCompact K) :
    ∃ C > 0, ∀ x ∈ K, ∀ t : ℝ, ‖fderiv ℝ (fun y => F y t) x‖ ≤ C * (1+|t|)^m := by
  let A := fun z : K × ℝ => fderiv ℝ (fun y => F y z.2) z.1.val
  have hh (e : X) : ∃ C, ∀ i : K × ℝ, ‖A i e‖ ≤ C * (1+|i.2|)^m := by
    obtain ⟨C,_,hC⟩ := (h.dir e).weight hk hc
    exact ⟨C,fun z => hC _ z.1.property _⟩
  obtain ⟨C,hC,H⟩ := weighted_op (v := fun z : K × ℝ => (1+|z.2|)^m)
    (fun _ => by positivity) A hh
  exact ⟨C,hC,fun x hx t => H (⟨x,hx⟩,t)⟩

lemma Bound.second (h : Bound O m F) (hk : K ⊆ O) (hc : IsCompact K) :
    ∃ C > 0, ∀ x ∈ K, ∀ t : ℝ,
      ‖fderiv ℝ (fderiv ℝ fun y => F y t) x‖ ≤ C * (1+|t|)^m := by
  let A := fun z : K × ℝ => (fderiv ℝ (fderiv ℝ fun y => F y z.2) z.1.val).flip
  have hh (e : X) : ∃ C, ∀ i : K × ℝ, ‖A i e‖ ≤ C * (1+|i.2|)^m := by
    obtain ⟨C,_,hC⟩ := (h.dir e).first hk hc
    refine ⟨C,fun z => ?_⟩
    have he : A z e = fderiv ℝ (fun y => pd F e y z.2) z.1.val := by
      ext w
      exact (flip_partial (h.reg.at_s (hk z.1.property) z.2) e w).symm
    rw [he]
    exact hC _ z.1.property _
  obtain ⟨C,hC,H⟩ := weighted_op (v := fun z : K × ℝ => (1+|z.2|)^m)
    (fun _ => by positivity) A hh
  exact ⟨C,hC,fun x hx t => by simpa only [A,ContinuousLinearMap.opNorm_flip] using H (⟨x,hx⟩,t)⟩
end

lemma Bound.error [FiniteDimensional ℝ X] (h : Bound O m F) (ho : IsOpen O) (hx : x ∈ O) :
    ∃ C > 0, ∀ᶠ y in 𝓝 x, ∀ t : ℝ,
      ‖F y t - F x t - pd F (y-x) x t‖ ≤ C * ‖y-x‖^2 * (1+|t|)^m := by
  obtain ⟨r,hr,hk⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
  obtain ⟨C,hC,h2⟩ := h.second hk (isCompact_closedBall x r)
  refine ⟨C,hC,?_⟩
  filter_upwards [closedBall_mem_nhds x hr] with y hy t
  let g := fun z => F z t
  have h1 (z) (hz : z ∈ closedBall x r) := h.reg.at_s (hk hz) t
  have hl (z) (hz : z ∈ closedBall x r) :
      ‖fderiv ℝ g z - fderiv ℝ g x‖ ≤ C*(1+|t|)^m * ‖z-x‖ :=
    (convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun a ha => ((h1 a ha).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))
      (fun a ha => h2 a ha t) (mem_closedBall_self hr.le) hz
  have hs : closedBall x ‖y-x‖ ⊆ closedBall x r :=
    closedBall_subset_closedBall (by rwa [← dist_eq_norm,← mem_closedBall])
  have hb (z) (hz : z ∈ closedBall x ‖y-x‖) :
      ‖fderiv ℝ g z - fderiv ℝ g x‖ ≤ C*(1+|t|)^m * ‖y-x‖ :=
    (hl z (hs hz)).trans (mul_le_mul_of_nonneg_left
      (by rwa [← dist_eq_norm,← mem_closedBall]) (by positivity))
  have hv := (convex_closedBall x ‖y-x‖).norm_image_sub_le_of_norm_fderiv_le'
    (𝕜 := ℝ) (f := g) (fun z hz => (h1 _ (hs hz)).differentiableAt (by simp))
    hb (mem_closedBall_self (norm_nonneg _)) (show y ∈ closedBall x ‖y-x‖ by rw [mem_closedBall,dist_eq_norm])
  exact hv.trans_eq (by ring)

end Corner.NormalODE
