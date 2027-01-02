module
public import Resonant.SurfacePDE.Bounds

@[expose] public noncomputable section
namespace Corner.SurfacePDE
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
  {r t a b c h C ε δ : ℝ} {i j m : ℕ}
open Surface (C2 Sheet grad energy form op)
variable {B : Sheet N} {ρ : Field N} {ξ ζ : B.space} {l ℓ : ℝ}
open TauCeti TauCeti.PDE
open Flatten (Endo asMatrix op_matrix euclid metric near_bounds)
open Elliptic (Mat Form)
open SurfaceSpec (DataSet μ)
open SurfaceLift (bump Chain Couple)
open Locality (band strip strip_compact strip_sub strip_domain band_sub band_open)
variable {T₀ : Collar B.d} {s : DataSet B a V ρ} {u₀ : Space B.hd}
variable (Z : Zone B T₀ χ)

def traceAt (d : Data N) (t : ℝ) (u : Field N) (y : E N) := u (d.atR y t)

lemma trace_smooth (hd : Geometry d) (hy : y ∈ d.surface) (t : ℝ) (hu : ContDiff ℝ 2 u) :
    ContDiffAt ℝ 2 (traceAt d t u) y :=
  hu.contDiffAt.comp y (contDiffAt_id.add
    ((contDiffAt_const (c := t)).smul ((Zoom.normal_inf hd hy).of_le (m := 2) (by simp))))

lemma pull (hd : Geometry d) (hy : y ∈ d.surface) (hu : ContDiff ℝ 2 u) (t : ℝ) :
    (shift d y t).adjoint (gradient u (d.atR y t)) =
      grad d (traceAt d t u) y + ⟪gradient u (d.atR y t),d.normal y⟫ • d.normal y := by
  have hn := (Zoom.normal_inf hd hy).differentiableAt (by simp)
  have he := (hasFDerivAt_id (𝕜 := ℝ) y).add (hn.hasFDerivAt.const_smul t)
  have hf := ((hu.differentiable (by decide)) _).hasFDerivAt.comp y he
  apply ext_inner_right ℝ
  intro e
  have hl : ⟪grad d (traceAt d t u) y,e⟫ =
      ⟪gradient u (d.atR y t),Corner.project d y e +
        t • fderiv ℝ d.normal y (Corner.project d y e)⟫ := by
    rw [grad,tang_inner,inner_gradient_left]
    exact DFunLike.congr_fun hf.fderiv _
  rw [ContinuousLinearMap.adjoint_inner_left,shift_apply,inner_add_left,hl,real_inner_smul_left,
    inner_add_right,inner_add_right]
  conv_rhs => lhs; lhs; rw [Corner.project,inner_sub_right,real_inner_smul_right]
  ring

namespace Zone
lemma read (hy : y ∈ B.D) (ht : t ∈ Z.I) (f : Field N) :
    bump T₀ B.D χ f (B.d.atR y t) = f y := by
  rw [SurfaceLift.atR B.label T₀ hy (Z.win ht),(Z.flat t ht).eq_of_nhds,one_mul]

lemma normal (hy : y ∈ B.D) (ht : t ∈ Z.I) (hf : C2 B.D f) :
    ⟪gradient (bump T₀ B.D χ f) (B.d.atR y t),B.d.normal y⟫ = 0 := by
  have ha : HasDerivAt (B.d.atR y) (B.d.normal y) t := by
    have hh := (((hasDerivAt_id' t).smul_const (B.d.normal y)).const_add y)
    rw [one_smul] at hh
    exact hh
  have hb := (SurfaceLift.smooth B.hd B.label T₀ Z.cut hf).differentiable (by decide)
  have he : (bump T₀ B.D χ f ∘ B.d.atR y) =ᶠ[𝓝 t] fun _ => f y := by
    have hi := (abs_le.mpr ht).trans_lt Z.small
    filter_upwards [Z.flat t ht,isOpen_Ioo.mem_nhds (abs_lt.mp hi)] with s hs hs'
    rw [Function.comp_apply,SurfaceLift.atR B.label T₀ hy (Ioo_subset_Icc_self hs'),hs,one_mul]
  rw [inner_gradient_left]
  exact ((hb _).hasFDerivAt.comp_hasDerivAt t ha).unique
    ((hasDerivAt_const t (f y)).congr_of_eventuallyEq he)

lemma pull_bump (hy : y ∈ B.D) (ht : t ∈ Z.I) (hf : C2 B.D f) :
    (shift B.d y t).adjoint (gradient (bump T₀ B.D χ f) (B.d.atR y t)) = grad B.d f y := by
  have hs := SurfaceLift.smooth B.hd B.label T₀ Z.cut hf
  have hm := B.label.1 hy
  rw [pull B.hd hm hs,Z.normal hy ht hf,zero_smul,add_zero]
  refine SliceForm.tang_congr B.hd hm ((trace_smooth B.hd hm t hs).differentiableAt (by decide))
    ((hf _ hy).differentiableAt (by decide)) ?_
  filter_upwards [Zoom.same_component B.hd hm] with z hz h
  exact Z.read ((Zoom.label_iff B.label hm (hz h)).mpr hy) ht f
end Zone

end Corner.SurfacePDE
