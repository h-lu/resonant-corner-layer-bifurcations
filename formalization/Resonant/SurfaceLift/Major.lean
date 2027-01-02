module
public import Resonant.SurfaceLift.Bounds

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

def cost (M : ℝ) := M * (3*M^2+2*(M*M)^2)

lemma cost_pos (hp : 0 < M) : 0 < cost M := by unfold cost; positivity

def mass (u : Field N) (x : E N) := u x^2 + ‖gradient u x‖^2

lemma major (hd : Geometry d) (hD : Label d D) (hc : Cut χ d.r₀) (hb : Bounds T χ M)
    (hf : C2 D f) (hy : y ∈ D) (ht : t ∈ window d) :
    jac d y t * mass (bump T D χ f) (d.atR y t) ≤
      cost M * (f y^2 + ‖grad d f y‖^2) := by
  have hm := bound hd hD hc hb hf hy ht
  have hp := hb.pos
  rw [cost,mul_assoc]
  apply mul_le_mul (hb.jacobian _ (hD.1 hy) _ ht) _ (by unfold mass; positivity) hp.le
  have hu : (χ t)^2 ≤ M^2 := by rw [← sq_abs]; gcongr; exact hb.value _ ht
  have hs := sq_nonneg (M*M*‖grad d f y‖ - M*|f y|)
  have hg := pow_le_pow_left₀ (norm_nonneg _) hm 2
  rw [mass,atR hD T hy ht,mul_pow]
  have he := mul_le_mul_of_nonneg_right hu (sq_nonneg (f y))
  linarith only [he,hg,hs,sq_nonneg (M*M*f y),sq_nonneg (M*‖grad d f y‖),
    congrArg (fun z => M^2 * z) (sq_abs (f y))]

lemma of_tube (hd : Geometry d) (hD : Label d D) (T : Collar d) (hf : ContinuousOn f d.closed)
    (hz : ∀ x ∉ d.tube D (window d), f x = 0) :
    (∫ x in d.Ω, f x) = ∫ y in D, (∫ t in window d, jac d y t * f (d.atR y t)) ∂area N := by
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hd.isOpen.measurableSet
    (inside hd hD) (fun x hx => hz _ hx.2)]
  exact Tube.integral (I := window d) hd T (Locality.label_compact hd hD) hD.1 isCompact_Icc
    (fun _ ht => short T ht) (hf.mono ((inside hd hD).trans subset_closure))

lemma integrated (hd : Geometry d) (hD : Label d D) (hf : ContinuousOn f d.closed) :
    IntegrableOn (fun y => ∫ t in window d, jac d y t * f (d.atR y t)) D (area N) := by
  have := Tube.finite hd hD.1
  have he := Tube.weighted_cont hd hD.1 (hf.mono ((inside hd hD).trans subset_closure))
  exact (Tube.integrable_prod_on hd (Locality.label_compact hd hD) hD.1
    (show IsCompact (window d) from isCompact_Icc) he).integral_prod_left

end Corner.SurfaceLift
