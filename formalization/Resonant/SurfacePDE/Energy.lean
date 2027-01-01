module
public import Resonant.SurfacePDE.Average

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

def density (T : Collar d) (q u g : Field N) (x : E N) :=
  tensor T x (gradient g x) (gradient u x) + mass T q x * u x * g x

def residual (B : Sheet N) (q f g : Field N) :=
  energy B.d B.D g f + surfacePair B.D (q*f) g

lemma gradient_cont (hg : ContDiff ℝ 2 g) : Continuous (gradient g) :=
  (InnerProductSpace.toDual ℝ (E N)).symm.continuous.comp
    (hg.continuous_fderiv (by decide))

namespace Zone
lemma continuous (hq : Smooth B.D q) (hu : ContDiff ℝ 2 u) (hg : ContDiff ℝ 2 g) :
    ContinuousOn (density T₀ q u g) Z.K := by
  have ht : ContinuousOn (tensor T₀) Z.K := fun x hx =>
    (Z.smooth hq hx).1.continuousAt.continuousWithinAt
  have hm : ContinuousOn (mass T₀ q) Z.K := fun x hx =>
    (Z.smooth hq hx).2.continuousAt.continuousWithinAt
  exact ((ht.clm_apply (gradient_cont hg).continuousOn).clm_apply
    (gradient_cont hu).continuousOn).add ((hm.mul hu.continuous.continuousOn).mul
      hg.continuous.continuousOn)

lemma cancel (hy : y ∈ B.D) (ht : t ∈ Z.I) (hf : C2 B.D f) (hg : ContDiff ℝ 2 g) (q : Field N) :
    jac B.d y t * density T₀ q (bump T₀ B.D χ f) g (B.d.atR y t) =
    ⟪grad B.d (traceAt B.d t g) y,grad B.d f y⟫ + q y * f y * traceAt B.d t g y := by
  have hm := B.label.1 hy
  obtain ⟨hρ,hπ⟩ := T₀.inverse _ hm _ (short T₀ (Z.win ht))
  have hj := (Tube.jac_pos B.hd T₀ hm (short T₀ (Z.win ht))).ne'
  have hp : ⟪B.d.normal y,grad B.d f y⟫ = 0 := perp B.hd hm _
  rw [density,tensor,mass,hρ,hπ,Z.read hy ht]
  change jac B.d y t * ((jac B.d y t)⁻¹ *
    ⟪(shift B.d y t).adjoint (gradient g (B.d.atR y t)),
      (shift B.d y t).adjoint (gradient (bump T₀ B.D χ f) (B.d.atR y t))⟫ + _) = _
  rw [Z.pull_bump hy ht hf,pull B.hd hm hg,inner_add_left,real_inner_smul_left,hp,
    mul_zero,add_zero,traceAt]
  field_simp

lemma integrate (hq : Smooth B.D q) (hf : C2 B.D f) (hg : ContDiff ℝ 2 g) :
    (∫ x in Z.K, density T₀ q (bump T₀ B.D χ f) g x) =
      residual B q f (average B.d Z.r g) := by
  have ha := avg_c2 B.hd B.label hg Z.r
  have h₁ := Surface.integral B.hd B.label ((Surface.grad_cont B.hd B.label ha).inner
    (Surface.grad_cont B.hd B.label hf))
  have h₂ := Surface.integral B.hd B.label ((((Surface.c2 hq).cont).mul hf.cont).mul ha.cont)
  have h := Tube.integral B.hd T₀ B.compact B.label.1
    (show IsCompact Z.I from isCompact_Icc) (fun _ ht => short T₀ (Z.win ht))
    (Z.continuous hq (SurfaceLift.smooth B.hd B.label T₀ Z.cut hf) hg)
  refine h.trans ?_
  erw [residual,energy,surfacePair,← integral_add h₁ h₂]
  refine setIntegral_congr_fun B.measurable fun y hy => ?_
  have hm := B.label.1 hy
  have hr : SliceForm.Along B.d y (fun z t => g (B.d.atR z t)) := by
    intro t _
    exact (hg.of_le (by decide : (1:ℕ∞ω) ≤ 2)).contDiffAt.comp _
      ((RefBuild.atR_smooth B.hd hm t).of_le (by simp))
  have hv : ContinuousOn (fun t => grad B.d (traceAt B.d t g) y) Z.I :=
    hr.cont.mono (fun _ ht => Z.win ht)
  have ht : Continuous (fun t => traceAt B.d t g y) :=
    hg.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
  simp only [Pi.mul_apply]
  rw [avg_grad B.hd hm hg,average,← integral_const_mul,← integral_add
    ((hv.inner continuousOn_const).integrableOn_compact isCompact_Icc)
    (ht.integrableOn_Icc.const_mul _)]
  exact setIntegral_congr_fun measurableSet_Icc fun t ht => Z.cancel hy ht hf hg q
end Zone

end Corner.SurfacePDE
