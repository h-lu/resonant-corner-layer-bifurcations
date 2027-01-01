module
public import Resonant.Physical.Calculus

/-! Local defining functions of finite differentiability suffice to detect
the original Neumann condition. In particular we need no uniform smooth
neighbourhood for a germ of class C^∞. -/
public noncomputable section
namespace Corner.Physical
open MeasureTheory Filter Set Topology Metric TopologicalSpace
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false
variable {N : ℕ} {d : Data N} {u f g : Field N} {x v : E N}

lemma grad_dir_pos (hn : gradient f x ≠ 0) : 0 < fderiv ℝ f x (gradient f x) := by
  rw [← inner_gradient_left,real_inner_self_eq_norm_sq]
  exact sq_pos_of_pos (norm_pos_iff.mpr hn)

lemma shift_limit (x v : E N) : Tendsto (fun s : ℝ => x + s • v) (𝓝 0) (𝓝 x) := by
  simpa using (show Continuous (fun s : ℝ => x + s • v) by fun_prop).tendsto 0

lemma defining_frontier (hd : Geometry d) (hf : DifferentiableAt ℝ f x)
    (hz : f x = 0) (hn : gradient f x ≠ 0) (hs : ∀ᶠ y in 𝓝 x, y ∈ d.Ω ↔ f y < 0) :
    x ∈ frontier d.Ω := by
  rw [hd.isOpen.frontier_eq]
  refine ⟨?_,fun h => absurd ((hs.self_of_nhds.mp h)) (not_lt.mpr hz.ge)⟩
  let v := gradient f x
  have ht := (shift_limit x v).mono_left (nhdsWithin_le_nhds (s := Iio 0))
  have hm := (hf.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero.mono_left (nhdsLT_le_nhdsNE _)
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [ht.eventually hs,hm.eventually (Ioi_mem_nhds (grad_dir_pos hn)),
    self_mem_nhdsWithin] with s he hl hneg
  rw [he]
  simp only [smul_eq_mul,hz,sub_zero] at hl
  by_contra! h
  exact (mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr (le_of_lt hneg)) h).not_gt hl

lemma same_defining_sign (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hz : f x = 0) (hz' : g x = 0) (hs : ∀ᶠ y in 𝓝 x, f y < 0 ↔ g y < 0) (v : E N) :
    0 ≤ fderiv ℝ f x v * fderiv ℝ g x v := by
  apply ge_of_tendsto (((hf.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero).mul
    (hg.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero)
  filter_upwards [((shift_limit x v).eventually hs).filter_mono nhdsWithin_le_nhds] with t h
  simp only [smul_eq_mul,hz,hz',sub_zero]
  rw [mul_mul_mul_comm]
  apply mul_nonneg (mul_self_nonneg _)
  by_cases h' : f (x + t • v) < 0
  · exact mul_nonneg_of_nonpos_of_nonpos h'.le (h.mp h').le
  · exact mul_nonneg (not_lt.mp h') (not_lt.mp (mt h.mpr h'))

lemma same_tangent (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hz : f x = 0) (hz' : g x = 0) (hn : gradient g x ≠ 0)
    (hs : ∀ᶠ y in 𝓝 x, f y < 0 ↔ g y < 0) (h : fderiv ℝ g x v = 0) :
    fderiv ℝ f x v = 0 := by
  by_contra h'
  have hp := same_defining_sign hf hg hz hz' hs
    (gradient g x + ((-1 - fderiv ℝ f x (gradient g x)) / fderiv ℝ f x v) • v)
  rw [map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,h,mul_zero,add_zero,
    div_mul_cancel₀ _ h',add_sub_cancel,neg_one_mul] at hp
  linarith [grad_dir_pos hn]

lemma tangent (hd : Geometry d) (hu : Neumann d u) (hf : DifferentiableAt ℝ f x)
    (hz : f x = 0) (hn : gradient f x ≠ 0) (hs : ∀ᶠ y in 𝓝 x, y ∈ d.Ω ↔ f y < 0) :
    fderiv ℝ f x (gradient u x) = 0 := by
  have hx := defining_frontier hd hf hz hn hs
  obtain ⟨w,hw⟩ := hd.domain.2.2.2 x hx
  have hh := hu x hx w hw
  obtain ⟨g,hg,hg₀,hgn,hg',rfl⟩ := hw
  apply same_tangent hf (hg.differentiableAt (by simp)) hz hg₀ hgn
    ((hs.and hg').mono fun _ h => h.1.symm.trans h.2)
  rw [map_smul,smul_eq_mul] at hh
  rw [← inner_gradient_left,real_inner_comm,inner_gradient_left]
  exact (mul_eq_zero.mp hh).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hgn))

end Corner.Physical
