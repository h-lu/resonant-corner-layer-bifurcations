module
public import Resonant.CircleFrame.Tangent

@[expose] public noncomputable section
namespace Corner.NormalGraph
open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
open MovingJet RadialJet BlockSpeed
variable {k n m j l : ℕ} {x y u w : E k} {Φ Ψ : E k → ℝ} {F G Q : E k → E k}
    {a b c d s t r A B C H ε δ η ρ p : ℝ} {J K : E k →L[ℝ] E k} {tor : Bool}
open NearZero
variable {θ α : E m} {v y₀ : E n} {Y : E m → E n → E n}
    {P : E m → E n → E k} {γ : E m → E n} {L : E n →L[ℝ] E n}
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

lemma horizontal {f : E m × E n → Z} (hf : DifferentiableAt ℝ f (θ,v)) (u : E m) :
    fderiv ℝ (fun t => f (t,v)) θ u = fderiv ℝ f (θ,v) (u,0) := by
  have h := hf.hasFDerivAt.comp (f := fun t => (t,v)) θ ((hasFDerivAt_id θ).prodMk (hasFDerivAt_const (𝕜 := ℝ) v θ))
  exact DFunLike.congr_fun h.fderiv u

lemma vertical {f : E m × E n → Z} (hf : DifferentiableAt ℝ f (θ,v)) (u : E n) :
    fderiv ℝ (fun t => f (θ,t)) v u = fderiv ℝ f (θ,v) (0,u) := by
  have h := hf.hasFDerivAt.comp (f := fun t => (θ,t)) v ((hasFDerivAt_const (𝕜 := ℝ) θ v).prodMk (hasFDerivAt_id v))
  exact DFunLike.congr_fun h.fderiv u

def lift (Y : E m → E n → E n) (p : E m × E n) := (p.1,Y p.1 p.2)

set_option synthInstance.maxHeartbeats 65000 in
lemma invert (hf : ContDiffAt ℝ ∞ (Function.uncurry Y) (θ,v))
    (hi : Function.Injective (fderiv ℝ (Y θ) v)) :
    Function.Bijective (fderiv ℝ (lift Y) (θ,v)) := by
  have hd := hf.differentiableAt (by simp)
  have he := (hasFDerivAt_fst (𝕜 := ℝ) (p := (θ,v))).prodMk hd.hasFDerivAt
  have h : Function.Injective (fderiv ℝ (lift Y) (θ,v)) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a,b⟩ hz
    erw [he.fderiv] at hz
    change (a,fderiv ℝ (Function.uncurry Y) (θ,v) (a,b)) = 0 at hz
    rw [Prod.mk_eq_zero] at hz ⊢
    refine ⟨hz.1,hi ?_⟩
    rw [map_zero]
    exact (vertical hd b).trans (by simpa only [hz.1] using hz.2)
  exact ⟨h,(LinearMap.injective_iff_surjective
    (f := (fderiv ℝ (lift Y) (θ,v)).toLinearMap)).mp h⟩

lemma implicit (hf : ContDiffAt ℝ ∞ (Function.uncurry Y) (θ,γ θ))
    (hi : Function.Injective (fderiv ℝ (Y θ) (γ θ))) (hz : ∀ t, Y t (γ t) = 0)
    (hd : ‖γ θ‖ < r) (hu : ∀ t u, ‖u‖ ≤ r → Y t u = 0 → u = γ t) :
    ContDiffAt ℝ ∞ γ θ := by
  have hb := invert hf hi
  let T := ContinuousLinearEquiv.ofBijective (fderiv ℝ (lift Y) (θ,γ θ))
    (LinearMap.ker_eq_bot.mpr hb.1) (LinearMap.range_eq_top.mpr hb.2)
  have h : ContDiffAt ℝ ∞ (lift Y) (θ,γ θ) := contDiffAt_fst.prodMk hf
  have he : HasFDerivAt (lift Y) (T : _ →L[ℝ] _) (θ,γ θ) :=
    (h.differentiableAt (by simp)).hasFDerivAt
  have hn : (∞:ℕ∞ω) ≠ 0 := by simp
  let G := h.localInverse he hn
  have hc : lift Y (θ,γ θ) = (θ,0) := by simp [lift,hz]
  have hs : ContDiffAt ℝ ∞ G (θ,0) := hc ▸ h.to_localInverse he hn
  have hg : G (θ,0) = (θ,γ θ) := by rw [← hc]; exact h.localInverse_apply_image he hn
  have hr : ∀ᶠ z in 𝓝 (θ,0), lift Y (G z) = z := by
    rw [← hc]
    exact (h.hasStrictFDerivAt he hn).eventually_right_inverse
  have hp : ContDiffAt ℝ ∞ (fun t => G (t,0)) θ :=
    hs.comp θ (contDiffAt_id.prodMk contDiffAt_const)
  apply hp.snd.congr_of_eventuallyEq
  have ht : ContinuousAt (fun t : E m => (t,(0:E n))) θ := continuousAt_id.prodMk continuousAt_const
  filter_upwards [ht.eventually hr,hp.snd.continuousAt.norm.eventually (gt_mem_nhds
    (show ‖(G (θ,0)).2‖ < r by rwa [hg]))] with t h₁ h₂
  change ((G (t,0)).1,Y (G (t,0)).1 (G (t,0)).2) = (t,0) at h₁
  rw [Prod.mk.injEq] at h₁
  have hh := h₁.2
  rw [h₁.1] at hh
  exact (hu t _ h₂.le hh).symm

end Corner.NormalGraph
