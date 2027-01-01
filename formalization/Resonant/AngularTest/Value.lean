module
public import Resonant.AngularCut.Test

@[expose] public noncomputable section
namespace Corner.AngularTest
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip Rayleigh Rungs
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ γ η d₀ A D B : ℝ} {S : Scale} {i j : Axis} {l k m n N : ℕ}
  {q p : Meridian.Index} {σ : Bool} {u w y f g : graph S.A} {T : Op S}
  {W : Submodule ℂ (graph S.A)} {P : Problem S}
open GroundBand
open SmallBand
open Carrier (Circular)
variable {U V : Wave} {F G : Line} {d d₁ d₂ : ℝ → ℂ} {e e₁ e₂ : Meridian.H}
open GroundSlice
open SmallEnergy
variable {u' w' w'' f' : graph S.A} {R : Strip.Field}
open AngularCut
variable {L₀ R₀ R₁ r₀ r₁ T₀ E₀ : ℝ}

lemma root_sum (a b : ℝ) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  nlinarith only [(Real.sqrt_le_iff.mp (le_refl (Real.sqrt a))).2,
    (Real.sqrt_le_iff.mp (le_refl (Real.sqrt b))).2,mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

def width (v : Normal) (S : Scale) := Real.sqrt (|S.d-v.a| * period)

lemma mass_bound (hr : Rep e (pureWave S d)) (ht : ∀ x ∈ Icc 0 period, ‖d x‖ ≤ T₀) :
    ‖e‖^2 ≤ period * T₀^2 := by
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := period)
    (f := fun x => ‖d x‖^2) (C := T₀^2) (fun x hx => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      rw [uIoc_of_le positive.le] at hx
      exact pow_le_pow_left₀ (norm_nonneg _) (ht x ⟨hx.1.le,hx.2⟩) 2)
  rw [Real.norm_eq_abs,← pure_sq hr,abs_of_nonneg (sq_nonneg _),sub_zero,abs_of_pos positive,
    mul_comm] at hb
  exact hb

lemma size_bound (G₀ : Ground v S γ) (hh : 0 < h) (hr : 0 < M.ρ) (hu : M.ρ ≤ D)
    (hf : Rep (J S.A f) (pureWave S d)) (ht : ∀ x ∈ Icc 0 period, ‖d x‖ ≤ T₀)
    (ha : ‖X S.A f‖ ≤ R₀) :
    AngularCut.size M h f ≤ width v S * T₀ + h*D*R₀ := by
  have ht' := (norm_nonneg _).trans (ht 0 (left_mem_Icc.mpr positive.le))
  have hp := Meridian.positive
  have he := mul_le_mul (le_abs_self (S.d-v.a)) (mass_bound hf ht)
    (sq_nonneg _) (abs_nonneg _)
  rw [AngularCut.size,(bottom hf).weight_eq G₀,angularEnergy]
  refine (root_sum ..).trans (add_le_add ((Real.sqrt_le_sqrt he).trans_eq ?_) ?_)
  · rw [← mul_assoc,Real.sqrt_mul (by positivity),Real.sqrt_sq ht']; rfl
  rw [← mul_pow,Real.sqrt_sq (by positivity)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hu hh.le) ha (norm_nonneg _) (mul_pos hh (hr.trans_le hu)).le

def gain (S : Scale) (γ C : ℝ) := Real.sqrt (C^2/margin S γ/(5*margin S γ))

def extra (S : Scale) (γ E₀ : ℝ) := Real.sqrt (E₀/(5*margin S γ))

lemma root_bound (G₀ : Ground v S γ)
    (hl : 5 * margin S γ * (AngularCut.size M h w' / h)^2 ≤
      C^2 / margin S γ * Rungs.weight M h f' + E₀) :
    AngularCut.size M h w' / h ≤ gain S γ C * AngularCut.size M h f' + extra S γ E₀ := by
  have he := margin_pos G₀
  have ht := (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ) < 5) he)).mpr
    ((mul_comm ..).trans_le hl)
  rw [add_div,mul_div_right_comm] at ht
  refine (Real.le_sqrt_of_sq_le ht).trans ((root_sum ..).trans_eq ?_)
  rw [Real.sqrt_mul (by positivity)]
  rfl

lemma divide (H : State v S M h m γ C D f w)
    (h₁ : (h*M.ρ)^2 * |x| ≤ h^2 * r * ((C+D) * s + h) + C*h*r*t) :
    |x| ≤ D^2*r*((C+D)*s + C*(t/h) + h) := by
  have hp := H.hpos
  have he : M.ρ^2 * |x| ≤ r*((C+D)*s + C*(t/h) + h) := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
    convert h₁ using 1
    · ring
    field_simp
    ring
  have hr := H.valid.rho
  have hi := pow_le_pow_left₀ (inv_pos.mpr hr).le H.inverse 2
  rw [mul_assoc (D^2)]
  refine le_trans ?_ (mul_le_mul hi he (mul_nonneg (sq_nonneg _) (abs_nonneg _)) (sq_nonneg _))
  rw [← mul_assoc,inv_pow,inv_mul_cancel₀ (sq_pos_of_pos hr).ne',one_mul]

end Corner.AngularTest
