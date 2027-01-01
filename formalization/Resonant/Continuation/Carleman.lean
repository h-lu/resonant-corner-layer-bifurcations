module
public import Resonant.Continuation.Conjugate

/-! Carleman inequality in an annulus. In the integrated conjugation
formula the two powers of the weight parameter have a common good sign. -/
@[expose] public noncomputable section
namespace Corner.UC
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ContDiff
set_option autoImplicit false
variable {N : ℕ} {u v : Field N} (y : E N) (b z τ : ℝ)

def charge (y : E N) (b τ : ℝ) (x : E N) :=
  32*τ^2*radius y x*gap y b x*(radius y x-gap y b x) + 8*τ*(3*radius y x-gap y b x)

lemma Xrad (x : E N) : X y (radius y) x = 2 * radius y x := by
  rw [X,(radius_d y x).fderiv]
  simp only [radius,smul_apply,innerSL_apply_apply,real_inner_self_eq_norm_sq]
  norm_num

lemma Xgap (x : E N) : X y (gap y b) x = -2 * radius y x := by
  have h := Xrad y x
  unfold X gap at *
  rw [fderiv_const_sub,neg_apply,h]
  ring

lemma potential_charge (x : E N) :
    -(potential y b τ x + X y (potential y b τ) x / 2) = charge y b τ x := by
  have hr := ((smooth_radius y (k := 1)).differentiable (by decide) x).hasFDerivAt
  have hg := ((smooth_gap y b (k := 1)).differentiable (by decide) x).hasFDerivAt
  have he := ((hr.const_mul (16*τ^2)).mul (hg.pow 2)).add
    ((hg.sub hr).const_mul (8*τ))
  have hr' := Xrad y x
  have hg' := Xgap y b x
  unfold X at hr' hg' ⊢
  unfold potential charge
  erw [he.fderiv]
  simp only [add_apply,sub_apply,smul_apply,smul_eq_mul,hr',hg',
    nsmul_eq_mul]
  ring

lemma charge_cont : Continuous (charge y b τ) := by
  have h := (smooth_radius y (k := 1)).continuous
  have g := (smooth_gap y b (k := 1)).continuous
  unfold charge
  fun_prop

lemma sq_compact (hc : HasCompactSupport u) : HasCompactSupport (fun x => u x ^ 2) := by
  simp only [sq]
  exact hc.mul_left

lemma conjugate_pairing (hu : ContDiff ℝ 2 u) (hc : HasCompactSupport u) :
    let v := weight y b z τ * u
    (∫ x, weight y b z τ x * Lap u x * M y v x) =
      ∫ x, 8*τ*gap y b x * (M y v x)^2 + charge y b τ x * v x ^ 2 := by
  let v := weight y b z τ * u
  have hv : ContDiff ℝ 2 v := (smooth_weight y b z τ).mul hu
  have hcv : HasCompactSupport v := hc.mul_left
  have hm := (M_smooth hv y).continuous
  have hcm := M_compact hcv y
  have h₁ : Integrable (fun x => Lap v x * M y v x) :=
    ((lap_cont hv).mul hm).integrable_of_hasCompactSupport hcm.mul_left
  have h₂ : Integrable (fun x => 8*τ*gap y b x * (M y v x)^2) :=
    ((continuous_const.mul (smooth_gap y b (k := 1)).continuous).mul
      (hm.pow 2)).integrable_of_hasCompactSupport (sq_compact hcm).mul_left
  have h₃ : Integrable (fun x => potential y b τ x * v x * M y v x) :=
    (((smooth_potential y b τ (k := 1)).continuous.mul hv.continuous).mul
      hm).integrable_of_hasCompactSupport hcm.mul_left
  have h₄ : Integrable (fun x => charge y b τ x * v x ^ 2) :=
    ((charge_cont y b τ).mul (hv.continuous.pow 2)
      ).integrable_of_hasCompactSupport (sq_compact hcv).mul_left
  have he : (fun x => weight y b z τ x * Lap u x * M y v x) =
      fun x => Lap v x * M y v x + (8*τ*gap y b x * (M y v x)^2 +
        potential y b τ x * v x * M y v x) := by
    ext x
    rw [conjugate y b z τ hu]
    unfold v
    ring
  have h₅ := potential_integral y (hv.of_le (by decide)) hcv
    (smooth_potential y b τ)
  simp_rw [potential_charge] at h₅
  dsimp only
  erw [he,integral_add h₁ (h₂.add h₃),integral_add h₂ h₃,rellich y hv hcv,
    zero_add,h₅,integral_add h₂ h₄]

lemma charge_lower {R : ℝ} (hR : 0 < R) (hτ : 1 ≤ τ*R)
    (x : E N) (hlo : R ≤ radius y x) (hhi : radius y x ≤ 5*R/4) :
    1 ≤ 8*τ*gap y (3*R/2) x ∧ 8*τ*R ≤ charge y (3*R/2) τ x := by
  have hτ' : 0 ≤ τ := nonneg_of_mul_nonneg_left (by linarith : 0 ≤ τ*R) hR
  have hg : R/4 ≤ gap y (3*R/2) x := by unfold gap; linarith
  have hg' : gap y (3*R/2) x ≤ radius y x := by unfold gap; linarith
  constructor
  · linarith [mul_le_mul_of_nonneg_left hg hτ']
  · have hp : 0 ≤ 32*τ^2*radius y x*gap y (3*R/2) x*(radius y x - gap y (3*R/2) x) := by
      have h₁ := sub_nonneg.mpr hg'
      have h₂ := hR.trans_le hlo
      have h₃ : 0 < gap y (3*R/2) x := by linarith
      positivity
    unfold charge
    linarith [mul_le_mul_of_nonneg_left hg' hτ',mul_le_mul_of_nonneg_left hlo hτ']

lemma M_zero {x : E N} (h : u =ᶠ[𝓝 x] 0) : M y u x = 0 := by
  rw [M,X,h.fderiv_eq,h.eq_of_nhds]
  simp

lemma weighted_bound {R : ℝ} (hR : 0 < R) (hτ : 1 ≤ τ*R)
    (hu : ContDiff ℝ 2 u) (hc : HasCompactSupport u)
    (hs : ∀ x ∈ tsupport u, R ≤ radius y x ∧ radius y x ≤ 5*R/4) :
    let E := weight y (3*R/2) z τ
    (8*τ*R) * (∫ x, (E x * u x)^2) ≤ ∫ x, (E x * Lap u x)^2 := by
  let b := 3*R/2
  let E := weight y b z τ
  let v := E * u
  let p := E * Lap u
  have hE : ContDiff ℝ 2 E := smooth_weight y b z τ
  have hv : ContDiff ℝ 2 v := hE.mul hu
  have hcv : HasCompactSupport v := hc.mul_left
  have hp : Continuous p := hE.continuous.mul (lap_cont hu)
  have hcp : HasCompactSupport p := (lap_compact hc).mul_left
  have hm := (M_smooth hv y).continuous
  have hcm := M_compact hcv y
  have h₁ : Integrable (fun x => p x * M y v x) :=
    (hp.mul hm).integrable_of_hasCompactSupport hcm.mul_left
  have h₂ : Integrable (fun x => 8*τ*gap y b x * (M y v x)^2 + charge y b τ x * v x ^ 2) :=
    ((((continuous_const.mul (smooth_gap y b (k := 1)).continuous).mul
      (hm.pow 2)).integrable_of_hasCompactSupport (sq_compact hcm).mul_left).add
      (((charge_cont y b τ).mul (hv.continuous.pow 2)
      ).integrable_of_hasCompactSupport (sq_compact hcv).mul_left))
  have h₃ := (sq_int hv.continuous hcv).const_mul (8*τ*R)
  have h₄ := sq_int hm hcm
  have h₅ := sq_int hp hcp
  have hlo : (∫ x, (M y v x)^2) + 8*τ*R * (∫ x, v x ^ 2) ≤
      ∫ x, p x * M y v x := by
    change _ ≤ ∫ x, E x * Lap u x * M y v x
    erw [conjugate_pairing y b z τ hu hc,← integral_const_mul,← integral_add h₄ h₃]
    refine integral_mono (h₄.add h₃) h₂ ?_
    intro x
    change M y v x ^ 2 + 8*τ*R*v x^2 ≤
      8*τ*gap y b x * (M y v x)^2 + charge y b τ x * v x ^ 2
    by_cases hx : x ∈ tsupport u
    · obtain ⟨h,h'⟩ := charge_lower y τ hR hτ x (hs x hx).1 (hs x hx).2
      exact add_le_add (le_mul_of_one_le_left (sq_nonneg _) h)
        (mul_le_mul_of_nonneg_right h' (sq_nonneg _))
    · have hz : v =ᶠ[𝓝 x] 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with t ht
        simp [v,ht]
      simp [M_zero y hz,hz.eq_of_nhds]
  have hhi : (∫ x, p x * M y v x) ≤ (∫ x, p x ^ 2) + ∫ x, (M y v x)^2 := by
    rw [← integral_add h₅ h₄]
    refine integral_mono h₁ (h₅.add h₄) ?_
    intro x
    change p x * M y v x ≤ p x ^ 2 + M y v x ^ 2
    nlinarith [sq_nonneg (p x - M y v x)]
  change 8*τ*R * (∫ x, v x ^ 2) ≤ ∫ x, p x ^ 2
  linarith

end Corner.UC
