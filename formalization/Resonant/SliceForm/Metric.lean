module
public import Resonant.SliceForm.Flat

@[expose] public noncomputable section
namespace Corner.SliceForm
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 470000
variable {V f g w φ : Line} {v : Normal} {r s t a b c h q M L R δ ε γ : ℝ}
  {n : ℕ} {j : LineJet}
open Physical Outside Compression Velocity
variable {N : ℕ} {d : Data N} {D : Set (E N)} {x y : E N} {T : Collar d}
  {u ψ : Field N} {U : Family N} {χ η : Line} {B C A c₀ l : ℝ}
variable {ρ : ℝ} {k : Line}
open NormalGap
variable {W : Coeff N} {P Q : Line} {K H : ℝ}
open RayForm
variable {z e ξ ζ : E N} {p m b₀ : Field N} {F G : E N → Line}
variable {X Y Z : ℝ → E N} {S : Line}

def physical (d : Data N) (y : E N) (u : Field N) (r : ℝ) :=
  Corner.project d y (gradient u (d.atR y r))

lemma lift_inner (hd : Geometry d) (hy : y ∈ d.surface)
    (hu : ClassicalField d u) (hr : r ∈ window d) (e : E N) :
    ⟪flat d y u r,e⟫ =
      ⟪gradient u (d.atR y r),Corner.project d y e + r •
        fderiv ℝ d.normal y (Corner.project d y e)⟫ := by
  have hn := (normal_reg hd hy).differentiableAt one_ne_zero
  have he := (hasFDerivAt_id (𝕜 := ℝ) y).add (hn.hasFDerivAt.const_smul r)
  have hf := ((hu.1 _ (ray_mem hd hy hr)).differentiableAt (by decide)).hasFDerivAt.comp y he
  rw [flat,tang_inner,inner_gradient_left]
  exact DFunLike.congr_fun hf.fderiv _

lemma delta_inner (hd : Geometry d) (hy : y ∈ d.surface)
    (hu : ClassicalField d u) (hr : r ∈ window d) (e : E N) :
    ⟪flat d y u r - physical d y u r,e⟫ =
      r * ⟪physical d y u r,fderiv ℝ d.normal y (Corner.project d y e)⟫ := by
  have hf (z : E N) : Corner.project d y (fderiv ℝ d.normal y z) = fderiv ℝ d.normal y z := by
    rw [Corner.project,Tube.normal_perp hd hy,zero_smul,sub_zero]
  rw [inner_sub_left,lift_inner hd hy hu hr,inner_add_right,real_inner_smul_right,
    physical,symmetry,symmetry,hf,add_sub_cancel_left]

lemma foot (hd : Geometry d) (T : Collar d) (hy : y ∈ d.surface) (hr : r ∈ window d)
    (e : E N) :
    let w := fderiv ℝ T.π (d.atR y r) e
    Corner.project d y w = w ∧ w + r • fderiv ℝ d.normal y w = Corner.project d y e := by
  intro w
  have hx := RefBuild.atR_mem hd hy (short T hr)
  have ht := T.inverse y hy r (short T hr)
  constructor
  · have he : ⟪d.normal y,w⟫ = 0 := by
      unfold w
      conv_lhs => lhs; rw [← ht.2]
      rw [Data.normal,real_inner_smul_left,inner_gradient_left,T.tangent hd hx,mul_zero]
    rw [Corner.project,he,zero_smul,sub_zero]
  have hp := (T.local_info _ hx).2.2.1.differentiableAt (by simp)
  have hs := (T.local_info _ hx).2.1.differentiableAt (by simp)
  have hn := (Zoom.normal_inf hd (RefBuild.foot_mem hx)).differentiableAt (by simp)
  have he : T.π + T.ρ • (d.normal ∘ T.π) =ᶠ[𝓝 (d.atR y r)] id :=
    ((RefBuild.region_open T).eventually_mem hx).mono fun _ hz =>
      (T.local_info _ hz).2.2.2.2.1.symm
  have hf := DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℝ)) e
  rw [fderiv_add hp (hs.smul (hn.comp _ hp)),fderiv_smul hs (hn.comp _ hp),
    fderiv_comp _ hn hp,add_apply,add_apply,smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply,← inner_gradient_left,RefBuild.normal_distance hd hx,
    Function.comp_apply,ht.1,ht.2,fderiv_id,ContinuousLinearMap.id_apply,← add_assoc] at hf
  exact eq_sub_of_add_eq hf

lemma reverse_inner (hd : Geometry d) (T : Collar d) (hy : y ∈ d.surface)
    (hu : ClassicalField d u) (hr : r ∈ window d) (e : E N) :
    ⟪physical d y u r,e⟫ = ⟪flat d y u r,fderiv ℝ T.π (d.atR y r) e⟫ := by
  obtain ⟨hp,he⟩ := foot hd T hy hr e
  rw [physical,symmetry,lift_inner hd hy hu hr,hp,he]


end Corner.SliceForm
