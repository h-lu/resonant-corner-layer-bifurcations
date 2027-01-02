module
public import Resonant.Cluster.Analytic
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

lemma inward {Ω : Set (E N)} (hf : DifferentiableAt ℝ f x)
    (hx : f x = 0) (he : ∀ᶠ u in 𝓝 x, u ∈ Ω ↔ f u < 0)
    (hy : fderiv ℝ f x y < 0) : y ∈ tangentConeAt ℝ Ω x := by
  let p := fun t : ℝ => x + t • y
  have hp : HasDerivAt p y 0 := by simpa [p] using ((hasDerivAt_id' (0:ℝ)).smul_const y).const_add x
  have hz : p 0 = x := by simp [p]
  have hh : DifferentiableAt ℝ f (p 0) := hz.symm ▸ hf
  have hd := hh.hasFDerivAt.comp_hasDerivAt 0 hp
  have ht := hd.tendsto_slope_zero_right
  rw [hz] at ht
  have hc := hp.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  rw [hz] at hc
  apply mem_tangentConeAt_of_add_smul_mem (tendsto_id'.mpr (nhdsGT_le_nhdsNE (0:ℝ)))
  filter_upwards [ht.eventually (gt_mem_nhds hy),hc.eventually he,self_mem_nhdsWithin]
    with t h₁ h₂ h₃
  apply h₂.mpr
  simp only [Function.comp_apply,zero_add,hz,hx,sub_zero,smul_eq_mul] at h₁
  exact neg_of_mul_neg_right h₁ (inv_nonneg.mpr (le_of_lt (mem_Ioi.mp h₃)))

lemma unique_closed (B : Base N) : UniqueDiffOn ℝ B.d.closed := by
  intro x hx
  by_cases hi : x ∈ B.d.Ω
  · exact (B.ok.isOpen.uniqueDiffWithinAt hi).closure
  have hfr : x ∈ frontier B.d.Ω := B.ok.isOpen.frontier_eq.symm ▸ ⟨hx,hi⟩
  obtain ⟨_,f,hf,hz,hn,he,_⟩ := B.ok.domain.2.2.2 x hfr
  have hs : Submodule.span ℝ (tangentConeAt ℝ B.d.Ω x) = ⊤ := by
    apply Submodule.eq_top_of_nonempty_interior'
    have hm : fderiv ℝ f x (-gradient f x) < 0 := by
      rw [map_neg,← inner_gradient_left]
      exact neg_neg_of_pos (real_inner_self_pos.mpr hn)
    refine ⟨-gradient f x,mem_interior_iff_mem_nhds.mpr ?_⟩
    exact mem_of_superset ((fderiv ℝ f x).continuous.continuousAt.preimage_mem_nhds
      (x := -gradient f x) (gt_mem_nhds hm)) fun _ hy =>
        Submodule.subset_span (inward (hf.differentiableAt (by simp)) hz he hy)
  apply UniqueDiffWithinAt.closure
  simp [uniqueDiffWithinAt_iff,hs,show x ∈ closure B.d.Ω from hx]


end Corner.Cluster
