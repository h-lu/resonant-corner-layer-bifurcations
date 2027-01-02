module
public import Resonant.Physical.Tangency

/-! A Lipschitz estimate for vanishing functions relative to a regular
level. Applied to the normal component of the classical gradient. -/
public noncomputable section
namespace Corner.Physical
open MeasureTheory Filter Set Topology Metric TopologicalSpace
open scoped ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
variable {N : ℕ} {d : Data N} {u f g : Field N} {x v : E N}

lemma local_division (hf : ContDiffAt ℝ 1 f x) (hz : f x = 0) (hn : gradient f x ≠ 0)
    (hg : ContDiffAt ℝ 1 g x) (hv : ∀ᶠ y in 𝓝 x, f y = 0 → g y = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 x, |g y| ≤ C * |f y| := by
  let L := fderiv ℝ f x
  let v := (L (gradient f x))⁻¹ • gradient f x
  have huv : L v = 1 := (map_smul L _ _).trans (inv_mul_cancel₀ (grad_dir_pos hn).ne')
  let F (y : E N) := y + (f y - L (y-x)) • v
  let I := ContinuousLinearEquiv.refl ℝ (E N)
  have h₀ : F x = x := by simp [F,hz]
  have hF : ContDiffAt ℝ 1 F x :=
    contDiffAt_id.add ((hf.sub (L.contDiff.contDiffAt.comp x
      (contDiffAt_id.sub contDiffAt_const))).smul contDiffAt_const)
  have hF' : HasFDerivAt F (I : E N →L[ℝ] E N) x := by
    have hh := (hasFDerivAt_id (𝕜 := ℝ) x).add
      (((hf.differentiableAt (by decide)).hasFDerivAt.sub
        (L.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const x))).smul_const v)
    simp only [ContinuousLinearMap.comp_id,show fderiv ℝ f x = L from rfl,
      sub_self,ContinuousLinearMap.zero_smulRight,add_zero] at hh
    exact hh
  have hE (y) : L (F y - x) = f y := by
    simp only [F, map_sub,map_add,map_smul,smul_eq_mul,huv]
    ring
  have hne : (1:ℕ∞ω) ≠ 0 := by decide
  let G := hF.localInverse hF' hne
  have hG₀ : G x = x := by
    have h : G (F x) = x := hF.localInverse_apply_image hF' hne
    rwa [h₀] at h
  have hG : ContDiffAt ℝ 1 G x := h₀ ▸ hF.to_localInverse hF' hne
  have hGF : ∀ᶠ y in 𝓝 x, G (F y) = y := (hF.hasStrictFDerivAt hF' hne).eventually_left_inverse
  have hFG : ∀ᶠ y in 𝓝 x, F (G y) = y := by
    have h : ∀ᶠ y in 𝓝 (F x), F (G y) = y := (hF.hasStrictFDerivAt hF' hne).eventually_right_inverse
    rwa [h₀] at h
  have hgG : ContDiffAt ℝ 1 (g ∘ G) x :=
    (show ContDiffAt ℝ 1 g (G x) by rwa [hG₀]).comp x hG
  obtain ⟨S,hS,hLip⟩ := hgG.exists_lipschitzOnWith_of_nnNorm_lt _
    (lt_add_one ‖fderiv ℝ (g ∘ G) x‖₊)
  let P (y : E N) := F y - f y • v
  have ht : Tendsto F (𝓝 x) (𝓝 x) := by simpa [h₀] using hF.continuousAt.tendsto
  have ht' : Tendsto G (𝓝 x) (𝓝 x) := by simpa [hG₀] using hG.continuousAt.tendsto
  have hp : Tendsto P (𝓝 x) (𝓝 x) := by
    have h : ContinuousAt P x := hF.continuousAt.sub (hf.continuousAt.smul continuousAt_const)
    simpa only [P,h₀,hz,zero_smul,sub_zero] using h.tendsto
  refine ⟨(↑(‖fderiv ℝ (g ∘ G) x‖₊+1) : ℝ)*‖v‖,by positivity,?_⟩
  filter_upwards [ht hS,hp hS,hGF,hp.eventually hFG,(ht'.comp hp).eventually hv] with y
    h₁ h₂ h₃ h₄ h₅
  have hzero : g (G (P y)) = 0 := by
    apply h₅
    rw [Function.comp_apply,← hE,h₄]
    simp only [P,map_sub,map_smul,smul_eq_mul,huv]
    have h := hE y
    rw [map_sub] at h
    linarith
  have hh := hLip.dist_le_mul _ h₁ _ h₂
  simp only [Function.comp_apply,h₃,hzero,sub_zero,P,
    dist_eq_norm,sub_sub_cancel,norm_smul,Real.norm_eq_abs] at hh
  exact hh.trans_eq (by ring)

lemma normal_bound (hd : Geometry d) (hu : ClassicalField d u)
    (hx : x ∈ frontier d.Ω) (hf : ContDiffAt ℝ 2 f x)
    (hz : f x = 0) (hn : gradient f x ≠ 0) (hs : ∀ᶠ y in 𝓝 x, y ∈ d.Ω ↔ f y < 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 x, |fderiv ℝ f y (gradient u y)| ≤ C * |f y| := by
  have hu' := hu.1 x (frontier_subset_closure hx)
  apply local_division (hf.of_le (by decide)) hz hn
  · exact (hf.fderiv_right (by decide : (1:ℕ∞ω)+1 ≤ 2)).clm_apply
      (smooth_grad (k := 1) (hu'.of_le (by decide)))
  · have hg : ContinuousAt (gradient f) x :=
      (smooth_grad (k := 1) (hf.of_le (by decide))).continuousAt
    filter_upwards [hf.eventually (by decide),hg.eventually_ne hn,hs.eventually_nhds]
      with y hy hy' hy'' h
    exact tangent hd hu.2 (hy.differentiableAt (by decide)) h hy' hy''

end Corner.Physical
