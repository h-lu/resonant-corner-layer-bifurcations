module
public import Resonant.FormSpeed.Form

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


lemma off (hd : ∀ᶠ t in 𝓝 h, OpTime.Regular M t) (hp : ¬ InBand h p)
    (S : Scale) (i j : Axis) : slope S M i j h p = 0 := by
  have hh := hd.self_of_nhds.hp
  have hs : ContinuousAt (fun t => 2*Rlog t) h :=
    continuousAt_const.mul (OpTime.log_smooth hh).continuousAt
  have he : (fun t => Strip.correction S M t i j p) =ᶠ[𝓝 h] (fun _ => (0:ℝ)) := by
    filter_upwards [hd,hs.eventually (gt_mem_nhds (lt_of_not_ge hp))] with t ht hx
    rw [Strip.correction,mask,ht.off hx.le,zero_mul]
  rw [slope,dot,he.deriv_eq,deriv_const,mul_zero]

lemma unit (hm : ModelSmooth M) (he : Shear.Error 1 (slope S M i₀ j₀)) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ p, |slope S M i₀ j₀ h p| ≤ 1 := by
  obtain ⟨m,A,hA,ha⟩ := he
  have ht := (Trial.widths m).const_mul A
  rw [mul_zero] at ht
  filter_upwards [ha,OpTime.neighborhood hm,ht.eventually (ge_mem_nhds zero_lt_one)] with h hh hd hb p
  by_cases hp : InBand h p
  · have hx : Shear.width p ≤ Trial.width h := add_le_add le_rfl hp
    refine (hh p).trans ?_
    rw [pow_one,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Shear.width_pos p).le hx m) hd.self_of_nhds.hp.le) hA.le).trans hb
  rw [off hd hp,abs_zero]
  exact zero_le_one

lemma on_shape (hv : Calibrated v) (hm : ModelSmooth M)
    (hb : Envelope.Smooth (betaZero v M)) (he : Shear.Error 1 (slope S M i₀ j₀)) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ p : Ripple.Window v M,
      ∀ X : ℂ × ℂ, ‖X‖ ≤ 4 →
      ‖mult (slope S M i₀ j₀ h) (rep (shape p X j₀))‖ ≤ C*h := by
  obtain ⟨m,A,hA,ha⟩ := he
  obtain ⟨B,hB,hg⟩ := shape_bound hv hm j₀ (m+2)
  have hp := Flux.base_pos
  refine ⟨A*B*Flux.baseSize,by positivity,?_⟩
  filter_upwards [ha,OpTime.neighborhood hm] with h hh hd p X hX
  have hr := (slope_good hd S i₀ j₀).rep (read (Meridian.mem (shape_ok hv hm hb p X j₀)))
  rw [show A*B*Flux.baseSize*h = A*h*B*Flux.baseSize by ring]
  refine Flux.Major.bound ?_ hr
  intro z x
  have he := hh (z,x)
  rw [pow_one] at he
  have h₁ := hg p X hX z x
  rw [pow_add] at h₁
  have h₂ := mul_le_mul_of_nonneg_right he
    (show 0 ≤ (1+|z|)^2 * ‖shape p X j₀ z x‖ by positivity)
  simp only [Pi.mul_apply,asWave,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  simp only [Shear.width] at h₂
  linarith only [h₂,mul_le_mul_of_nonneg_left h₁ (mul_pos hA hd.self_of_nhds.hp).le]


end Corner.FormSpeed
