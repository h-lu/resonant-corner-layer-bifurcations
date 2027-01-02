module
public import Resonant.Branches.Taylor

@[expose] public noncomputable section
namespace Corner.Turning
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
variable {f g : Line} {r d e c a b l u x y t : ℝ}


structure Peak (f : Line) (r b : ℝ) : Prop where
  inside : |b| < r
  critical : deriv f b = 0
  strict : ∀ t : ℝ, |t| ≤ r → t ≠ b → f t < f b

structure Shape (f : Line) (r d e : ℝ) : Prop extends Arc f r d e where
  left : f (-r) < 0
  right : f r < 0
  belowL : f (-r) < f 0
  belowR : f r < f 0

lemma Peak.maximal (h : Peak f r b) (ht : |t| ≤ r) : f t ≤ f b := by
  rcases eq_or_ne t b with rfl|he
  · exact le_rfl
  exact (h.strict _ ht he).le

lemma critical (hb : |b| < r) (hm : ∀ t : ℝ, |t| ≤ r → f t ≤ f b) :
    deriv f b = 0 :=
  IsLocalMax.deriv_eq_zero ((continuousAt_id.abs.eventually
    (Iic_mem_nhds hb)).mono fun _ h => hm _ h : IsLocalMax f b)

namespace Arc
variable (h : Arc f r d e)
include h

lemma continuous : ContinuousOn f (Icc (-r) r) :=
  fun _ hx => (h.smooth _ (abs_le.mpr hx)).continuousAt.continuousWithinAt

lemma maximal (hb : |b| < r) (hh : deriv f b = 0) : Peak f r b := by
  refine ⟨hb,hh,fun t ht ht' => ?_⟩
  have he := h.drop hb.le ht
  rw [hh,mul_zero,add_zero] at he
  exact he.trans_lt (sub_lt_self _ (mul_pos (div_pos (sq_pos_of_pos h.speed) (by norm_num))
    (sq_pos_of_ne_zero (sub_ne_zero.mpr ht'))))

lemma side (h₀ : |f 0| ≤ d^2/32*r^2) (h₁ : |deriv f 0| ≤ d^2/32*r)
    (ht : |t| = r) : f t < 0 ∧ f t < f 0 := by
  have h2 := h.drop ((abs_zero (α := ℝ)).le.trans h.pos.le) ht.le
  have hsq : t^2 = r^2 := (sq_abs t).symm.trans (congrArg (·^2) ht)
  have hl : t * deriv f 0 ≤ r * (d^2/32*r) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,ht]
    exact mul_le_mul_of_nonneg_left h₁ h.pos.le
  rw [sub_zero,hsq] at h2
  have hp := mul_pos (sq_pos_of_pos h.speed) (sq_pos_of_pos h.pos)
  constructor <;> linarith only [h2,hl,hp,(abs_le.mp h₀).2]

lemma shape (h₀ : |f 0| ≤ d^2/32*r^2) (h₁ : |deriv f 0| ≤ d^2/32*r) : Shape f r d e := by
  have hl := h.side h₀ h₁ (show |-r| = r by rw [abs_neg,abs_of_pos h.pos])
  have hr := h.side h₀ h₁ (abs_of_pos h.pos)
  exact ⟨h,hl.1,hr.1,hl.2,hr.2⟩

end Arc

lemma Shape.peak (h : Shape f r d e) : ∃ b, Peak f r b := by
  have h0 : (0:ℝ) ∈ Icc (-r) r := ⟨neg_nonpos.mpr h.pos.le,h.pos.le⟩
  obtain ⟨b,hb,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨0,h0⟩ h.continuous
  have hi : |b| < r := by
    have he : f 0 ≤ f b := hm h0
    exact abs_lt.mpr ⟨lt_of_le_of_ne hb.1 (fun hh => h.belowL.not_ge (hh.symm ▸ he)),
      lt_of_le_of_ne hb.2 (fun hh => h.belowR.not_ge (hh ▸ he))⟩
  exact ⟨b,h.maximal hi (critical hi fun _ hx => hm (abs_le.mp hx))⟩
end Corner.Turning
