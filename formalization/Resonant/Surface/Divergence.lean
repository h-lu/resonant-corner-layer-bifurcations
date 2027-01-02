module
public import Resonant.Surface.Extend

@[expose] public noncomputable section
namespace Corner.Surface
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 470000
open Physical Outside
open SliceForm (tang tang_inner symmetry perp)
open Virial (divergence)
open Compression (window short)
variable {N n : ℕ} {d : Data N} {x y z e w : E N} {D : Set (E N)} {T : Collar d}
  {f g u p q V : Field N} {X Y : E N → E N} {χ η : Line} {v : Normal} {W : Coeff N}
  {r s t a b c h C K ε δ : ℝ} {i j m : ℕ}

lemma regular (hd : Geometry d) (T : Collar d) (hy : y ∈ d.surface)
    (ht : |t| < d.r₀) (hx : ContDiffAt ℝ 1 X y) :
    ContDiffAt ℝ 1 (X ∘ T.π) (d.atR y t) := by
  have hi := T.local_info _ (RefBuild.atR_mem hd hy (ht.trans T.radius))
  apply ContDiffAt.comp _ _ (hi.2.2.1.of_le (by simp))
  rwa [(T.inverse _ hy _ (ht.trans T.radius)).2]

lemma divergence_at (hd : Geometry d) (hD : Label d D) (T : Collar d) (hy : y ∈ D)
    (ht : |t| < d.r₀) (hc : ContDiff ℝ ∞ χ)
    (hx : ContDiffAt ℝ 1 X y) (hp : ⟪d.normal y,X y⟫ = 0) :
    divergence (extend T D χ X) (d.atR y t) =
      χ t * divergence (X ∘ T.π) (d.atR y t) := by
  have ha := RefBuild.atR_mem (T := T) hd (hD.1 hy) (ht.trans T.radius)
  have hu := (T.local_info _ ha).2.1.differentiableAt (by simp)
  have hf := hc.differentiable (by simp)
  have hg := (regular hd T (hD.1 hy) ht hx).differentiableAt one_ne_zero
  obtain ⟨he,he'⟩ := T.inverse y (hD.1 hy) t (ht.trans T.radius)
  have hi : divergence (extend T D χ X) (d.atR y t) =
      divergence ((χ ∘ T.ρ) • (X ∘ T.π)) (d.atR y t) := by
    rw [divergence,divergence,(across hd hD T hy ht χ X).fderiv_eq]
  rw [hi,Virial.divergence_smul ((hf _).comp _ hu) hg,fderiv_comp _ (hf _) hu,
    ContinuousLinearMap.comp_apply,← inner_gradient_left (f := T.ρ),RefBuild.normal_distance hd ha,
    Function.comp_apply,Function.comp_apply,he,he',hp,map_zero,add_zero]

lemma div_cont (hx : ContDiffAt ℝ 1 X x) : ContinuousAt (divergence X) x := by
  unfold ContinuousAt divergence
  apply tendsto_finsetSum
  intro i _
  exact (EuclideanSpace.proj i : E N →L[ℝ] ℝ).continuous.continuousAt.comp
    ((hx.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const)

lemma zero (hd : Geometry d) (hD : Label d D) (T : Collar d) (ht : s < d.r₀)
    (hc : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ Ioo (-s) s) (hx : ∀ y ∈ D, ContDiffAt ℝ 1 X y) :
    (∫ x in d.tube D (slab s), divergence (extend T D χ X) x) = 0 := by
  have hi := supported hd hD T hs X
  have hu : d.tube D (slab s) ⊆ d.Ω := by
    rintro _ ⟨y,hy,t,hr,rfl⟩
    exact T.interior hd (hD.1 hy) ((abs_le.mpr hr).trans_lt ht)
  have hg : ∀ x ∉ d.tube D (slab s), divergence (extend T D χ X) x = 0 := by
    intro x hr
    simp [divergence,fderiv_of_notMem_tsupport ℝ (mt (@hi x) hr)]
  have he := (Virial.divergence_zero hd (smooth_extend hd hD T ht hc hs hx) (hi.trans hu)).2
  rwa [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hm => hg x (mt (@hu x) hm)),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hg] at he

end Corner.Surface
