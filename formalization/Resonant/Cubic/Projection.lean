module
public import Resonant.Cubic.Gap
public import Resonant.Cubic.Fourth

/-! Termwise bounds on the genuine energy resolvent in a complete
Hilbert basis. The correction for the ground projection is charged
through its squared coefficient, without choosing an enumeration. -/
public noncomputable section
namespace Corner.Cubic
open MeasureTheory Filter Set Topology Tangential.LineForm Energy
open scoped RealInnerProductSpace
set_option autoImplicit false

variable {v : Normal} {f : Line} {l : ℝ} {B : Weight} {d : ℝ}

lemma odd_cancel (hv : Calibrated v) (hf : LineMode v.lower l f) (hz : f 0 = 0) :
    (∫ t, v.φ t ^ 2 * f t) = 0 := by
  have hm := hf.transfer
  have he := (hm.reflect hv.lower.confines).match_Cauchy hv.lower.confines hm
    (s := 0) (c := -1) (by simp [hz]) (by rw [hm.reflect_deriv]; simp)
  have ho (t) : f (-t) = -f t := by simpa using congrFun he t
  have h := integral_neg_eq_self (fun t => v.φ t ^ 2 * f t) volume
  simp only [hv.even _,ho,mul_neg,integral_neg] at h
  linarith

lemma ground_proj (hv : Calibrated v) (hf : LineMode v.lower (-v.a) f) :
    (∫ t, v.φ t ^ 2 * f t) = (∫ t, v.φ t ^ 3) * (∫ t, v.φ t * f t) := by
  rcases hf.eq_or_neg_of_smul hv.mode (hf.transfer.simple hv.lower.confines hv.mode.transfer)
    with rfl|rfl
  · simp only [← sq,← pow_succ,hv.mode.2.2.1,mul_one]
  · simp only [Pi.neg_apply,mul_neg,integral_neg,← sq,← pow_succ,hv.mode.2.2.1,mul_one]

lemma scalar_bound {a k x z : ℝ} (hk : 0 ≤ k) (he : k*z = x) (hle : a ≤ k) :
    a * (x * z) ≤ x * x := by
  rw [← he]
  have h := mul_le_mul_of_nonneg_right hle (mul_nonneg hk (sq_nonneg z))
  linarith

lemma bound_zero (hv : Calibrated v) (hf : LineMode v.lower l f)
    {z x p : ℝ} (hx : x = ∫ t, v.φ t ^ 2 * f t) (hp : p = ∫ t, v.φ t * f t)
    (he : l*z = x) :
    3*v.a * (x*z) ≤ 5*(x*x) - 8*(∫ t, v.φ t ^ 3)^2 * (p*p) := by
  by_cases h : l = -v.a
  · subst l
    have hh := (hx.trans (ground_proj hv hf)).trans
      (congrArg ((∫ t, v.φ t ^ 3) * ·) hp.symm)
    have hh' := congrArg (fun y : ℝ => y^2) hh
    linarith [congrArg (x * ·) he]
  · have hz := hp.trans (hv.mode.transfer.orthogonal hf.transfer hv.lower.confines (Ne.symm h))
    rw [hz]
    by_cases h₀ : f 0 = 0
    · rw [hx,odd_cancel hv hf h₀]
      simp
    have hl := even_gap hv hf.transfer h₀ h
    have hh := scalar_bound (by linarith [hv.a_pos] : 0 ≤ l) he hl.le
    linarith

lemma entry {e u : graph B} {F : H} {κ t : ℝ}
    (hu : Forced u (d-t) F) (he : Eigen e κ) :
    (κ - d + t) * ⟪J B e,J B u⟫ = ⟪F,J B e⟫ := by
  have h := hu e
  rw [real_inner_comm e,real_inner_comm (J B e) (J B u),he] at h
  linarith

lemma projection_bound (hv : Calibrated v) (hs : Shift v.lower B d)
    {u w : graph B} {F P : H} (hf : ⇑F =ᵐ[volume] fun t => v.φ t ^ 2)
    (hp : ⇑P =ᵐ[volume] v.φ)
    (hu : Forced u (d-0) F) (hw : Forced w (d-4*v.a) F) :
    3*v.a * (2*⟪F,J B u⟫ + ⟪F,J B w⟫) ≤
      11*⟪F,F⟫ - 16*(∫ t, v.φ t ^ 3)^2 * ⟪P,P⟫ := by
  obtain ⟨s,b,κ,e,hj,he,_⟩ := basis hs.lower
  have h₀ := b.hasSum_inner_mul_inner F (J B u)
  have h₄ := b.hasSum_inner_mul_inner F (J B w)
  refine hasSum_le ?_ (((h₀.mul_left 2).add h₄).mul_left (3*v.a))
    (((b.hasSum_inner_mul_inner F F).mul_left 11).sub
      ((b.hasSum_inner_mul_inner P P).mul_left (16*(∫ t, v.φ t ^ 3)^2)))
  intro i
  have hn : ‖J B (e i)‖ = 1 := by rw [hj]; exact b.orthonormal.1 _
  have hmode := (he i).mode hn hs.equation
  have hm : LineMode v.lower (κ i - d) (rep (e i)) := mode_of_transfer hmode.1 hmode.2
  have h := entry hu (he i)
  rw [add_zero] at h
  have hb₀ := bound_zero hv hm (inner_ae hf (rep_ae (e i))) (inner_ae hp (rep_ae (e i))) h
  have ha := hv.first.2 _ _ hm
  have hb₄ := scalar_bound (by linarith [hv.a_pos] : 0 ≤ κ i-d+4*v.a)
    (entry hw (he i)) (by linarith : 3*v.a ≤ κ i-d+4*v.a)
  rw [← hj,real_inner_comm F (J B (e i)),real_inner_comm P (J B (e i))]
  linarith

end Corner.Cubic
