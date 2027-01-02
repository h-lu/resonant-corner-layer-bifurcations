module
public import Resonant.SurfaceLift.Major

@[expose] public noncomputable section
namespace Corner.SurfaceLift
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
open Surface (C2 Sheet grad energy Rep)
open Compression (lift lift_at lift_out inside lift_near)
variable {B : Sheet N} {A L M : ℝ} {ξ ζ : B.space} {v₁ v₂ : Space B.hd}

lemma mass_cont (hu : ContDiff ℝ 2 u) (d : Data N) : ContinuousOn (mass u) d.closed :=
  (hu.continuous.continuousOn.pow _).add
    ((Physical.grad_cont (d := d) fun _ _ => hu.contDiffAt.of_le (by decide)).norm.pow _)

lemma mass_out (hd : Geometry d) (hD : Label d D) (T : Collar d)
    (hx : x ∉ d.tube D (window d)) (χ : Line) (f : Field N) :
    mass (bump T D χ f) x = 0 := by
  have he := out hd hD T hx χ f
  rw [mass,gradient,he.self_of_nhds,he.fderiv_eq]
  simp

lemma controlled (hd : Geometry d) (hy : y ∈ d.surface) (hf : ContinuousOn f d.closed) :
    IntegrableOn (fun t => jac d y t * f (d.atR y t)) (window d) volume :=
  ((Tube.jac_cont d y).continuousOn.mul (Compression.radial_cont hd hy hf)).integrableOn_compact
    isCompact_Icc

def surface (d : Data N) (f : Field N) (y : E N) := f y^2 + ‖grad d f y‖^2

def price (d : Data N) (M : ℝ) := volume.real (window d)*cost M

lemma price_pos (hd : Geometry d) (hp : 0 < M) : 0 < price d M := by
  apply mul_pos _ (cost_pos hp)
  rw [window,Real.volume_real_Icc]
  have hp' := hd.tube.1
  simp [hp',sub_neg_eq_add,add_pos hp' hp']

lemma upper (hd : Geometry d) (hD : Label d D) (hc : Cut χ d.r₀) (hb : Bounds T χ M)
    (hf : C2 D f) : (∫ x in d.Ω, mass (bump T D χ f) x) ≤
      price d M * ∫ y in D, surface d f y ∂area N := by
  have hq := mass_cont (smooth hd hD T hc hf) d
  have hs : ContinuousOn (surface d f) D :=
    (hf.cont.pow _).add ((Surface.grad_cont hd hD hf).norm.pow _)
  rw [of_tube hd hD T hq (fun _ hx => mass_out hd hD T hx _ _),← integral_const_mul]
  apply integral_mono_ae (integrated hd hD hq) ((Surface.integral hd hD hs).const_mul _)
  filter_upwards [ae_restrict_mem (Locality.label_compact hd hD).measurableSet] with y hy
  have hl : IntegrableOn (fun _ : ℝ => cost M * surface d f y) (window d) volume :=
    continuousOn_const.integrableOn_compact isCompact_Icc
  refine (setIntegral_mono_on (controlled hd (hD.1 hy) hq) hl measurableSet_Icc
    (fun _ ht => major hd hD hc hb hf hy ht)).trans_eq ?_
  rw [setIntegral_const,smul_eq_mul,price,mul_assoc]

end Corner.SurfaceLift
