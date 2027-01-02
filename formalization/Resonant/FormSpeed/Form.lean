module
public import Resonant.FormSpeed.Rate

@[expose] public noncomputable section
namespace Corner.FormSpeed
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {P Q : Problem S}
  {u w y : graph S.A} {A B T : Op S} {k i j n m : ℕ}
  {a b c h s t C K r δ ρ ε : ℝ} {M : Cylinder} {v : Normal} {L : Levels}
open Strip
variable {p : Plane} {i₀ j₀ : Axis}

open Rayleigh Doublet
open scoped BoundedContinuousFunction
variable {F G : ℝ → Strip.Field} {g f : Wave} {Y Y₁ Y₂ : H} {d z x : ℝ}
  {p₁ : Ripple.Window v M} {X₀ : ℂ × ℂ}


def total (M : Cylinder) (h : ℝ) (u : graph S.A) :=
  ∑ i, ∑ j, (⟪jet S h i u,mult (slope S M i j h) (jet S h j u)⟫_ℂ).re

def dt (M : Cylinder) (h : ℝ) (u : graph S.A) :=
  ∑ i, ∑ j, energy (entry S (dot (fun t => Strip.correction S M t i j) h) i j) u

lemma total_eq (hd : ∀ᶠ t in 𝓝 h, OpTime.Regular M t) (u : graph S.A) :
    h * dt M h u = total M h u := by
  simp only [dt,total,Finset.mul_sum,pair hd]

lemma patch_deriv (hd : ∀ᶠ t in 𝓝 h, OpTime.Regular M t) (u : graph S.A) :
    HasDerivAt (fun t => energy (patch S M t) u) (dt M h u) h := by
  have he (t : ℝ) : energy (patch S M t) u =
      ∑ i, ∑ j, energy (entry S (Strip.correction S M t i j) i j) u := by
    simp only [energy,patch,sum_apply,inner_sum,Complex.re_sum]
  simp_rw [he]
  exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
    entry_deriv (OpTime.local_correction hd S i j) u i j

lemma core_deriv (M : Cylinder) (h : ℝ) (u : graph S.A) :
    HasDerivAt (fun t => energy (central S M t) u)
      (2*h*M.ρ^2 * ‖Meridian.X S.A u‖^2) h := by
  simp_rw [Rungs.central_eq]
  have he := (((((hasDerivAt_id' h).mul_const M.ρ).pow 2).sub_const 1).mul_const
    (‖Meridian.X S.A u‖^2)).const_add (‖u‖^2)
  convert he.sub_const (S.d * Rayleigh.mass u) using 1
  norm_num only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  ring

lemma op_deriv (hd : ∀ᶠ t in 𝓝 h, OpTime.Regular M t) (u : graph S.A) :
    HasDerivAt (fun t => energy (operator S M t 0) u)
      (2*h*M.ρ^2 * ‖Meridian.X S.A u‖^2 + dt M h u) h := by
  have he (t : ℝ) : energy (operator S M t 0) u =
      energy (central S M t) u + energy (patch S M t) u := by
    rw [operator,energy_add]
    simp [energy,add_apply]
  simp_rw [he]
  exact (core_deriv M h u).add (patch_deriv hd u)



theorem log_formula (hs : S.L.potential = v.lower) (hd : ∀ᶠ t in 𝓝 h, OpTime.Regular M t)
    (hf : rapidWave f) :
    period * logD 1 (fun t => (cylinderForm v M t 0 f f).re) h =
      2*(h*M.ρ)^2 * ‖Meridian.X S.A (Meridian.lift S hf)‖^2 +
        total M h (Meridian.lift S hf) := by
  have hd' := op_deriv hd (Meridian.lift S hf)
  let a := 2*h*M.ρ^2 * ‖Meridian.X S.A (Meridian.lift S hf)‖^2 + dt M h (Meridian.lift S hf)
  have he := Motion.form_deriv (m := 0) hs (hd.mono fun _ ht => ht.toValid)
    (lifted S hf) (a := a/period) (by rwa [mul_div_cancel₀ _ Meridian.positive.ne'])
  rw [RefBuild.log_one he.differentiableAt,he.deriv,mul_left_comm period h,
    mul_div_cancel₀ _ Meridian.positive.ne',← total_eq hd]
  unfold a
  ring


end Corner.FormSpeed
