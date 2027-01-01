module
public import Resonant.Prescription.Targets

@[expose] public noncomputable section
namespace Corner.Prescription
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 550000
open scoped ContDiff
open MeasureTheory TopologicalSpace Turning
open scoped RealInnerProductSpace
variable {N : ℕ} {d : Data N} {D : Set (E N)} {p : Pulses N}
  {i j n k M : ℕ} {a b c ρ r s t x y z H δ η ε L A B R T K θ σ : ℝ}
  {v : Normal} {U V : Family N} {f g m w : Line} {χ : ScalarChart N} {P : Chart N}
  {ι : Type} {l : Filter ι}


def coeff (f : Line) (c η δ t : ℝ) :=
  if η < 0 then -f t / rad c η δ t else divided f (low c η δ) (high c η δ) t

structure Factored (f : Line) (r a c η δ ε : ℝ) : Prop where
  smooth : ∀ t, |t| ≤ r → ContDiffAt ℝ ∞ (coeff f c η δ) t
  approx : ∀ t, |t| ≤ r → |coeff f c η δ t - a^2| ≤ ε/2
  equation : ∀ t, -f t = coeff f c η δ t * rad c η δ t

lemma divided_smooth (hs : ∀ t, |t| ≤ r → ContDiffAt ℝ ∞ f t)
    (hx : |x| < r) (hy : |y| < r) (ht : |t| ≤ r) :
    ContDiffAt ℝ ∞ (divided f x y) t :=
  (smooth_slope (smooth_slope hs hx) hy t ht).neg

lemma separated_bound (hf : Curved f r a ε) (hw : Schedule r c η δ)
    (he : Encoded f a c η δ) (hn : η < 0) (ht : |t| ≤ r) :
    |-f t / rad c η δ t - a^2| ≤ ε/2 := by
  obtain ⟨hv,hd⟩ := he.1 hn.le
  obtain ⟨x,hx,h⟩ := taylor hf.smooth hw.center_lt.le ht
  have hr := rad_pos hn hw.pos c t
  have hs : -f t - a^2 * rad c η δ t =
      -(iteratedDeriv 2 f x + 2*a^2)/2 * (t-c*δ)^2 := by
    rw [hd,hv] at h
    unfold rad
    linear_combination -h
  rw [div_sub' hr.ne',mul_comm (rad c η δ t),hs,abs_div,abs_of_pos hr,div_le_iff₀ hr,
    abs_mul,abs_div,abs_neg,abs_of_pos (two_pos : (0:ℝ) < 2),abs_of_nonneg (sq_nonneg (t-c*δ))]
  have he' := hf.bound x hx
  exact mul_le_mul (div_le_div_of_nonneg_right he' two_pos.le)
    (by unfold rad; linarith only [mul_nonpos_of_nonpos_of_nonneg hn.le (sq_nonneg δ)]) (sq_nonneg _)
    (div_nonneg ((abs_nonneg _).trans he') two_pos.le)

theorem factor (hf : Curved f r a ε) (hw : Schedule r c η δ)
    (he : Encoded f a c η δ) : Factored f r a c η δ ε := by
  rcases lt_or_ge η 0 with hn|hn
  · refine ⟨fun t ht => ?_,fun t ht => ?_,fun t => ?_⟩
    · have hr : ContDiff ℝ ∞ (rad c η δ) := by unfold rad; fun_prop
      rw [show coeff f c η δ = fun x => -f x / rad c η δ x from
        funext fun x => by rw [coeff,ite_eq_left hn]]
      exact (hf.smooth t ht).neg.div hr.contDiffAt (rad_pos hn hw.pos c t).ne'
    · rw [coeff,ite_eq_left hn]
      exact separated_bound hf hw he hn ht
    rw [coeff,ite_eq_left hn,div_mul_cancel₀ _ (rad_pos hn hw.pos c t).ne']
  have he' : coeff f c η δ = divided f (low c η δ) (high c η δ) := by
    funext t
    rw [coeff,ite_eq_right hn.not_gt]
  refine ⟨fun t ht => he' ▸ divided_smooth hf.smooth hw.left hw.right ht,fun t ht => ?_,fun t => ?_⟩
  · rw [he']
    exact divided_bound hf hw.left hw.right ht
  rw [he',rad_mul hn]
  rcases hn.eq_or_lt with hz|hp
  · subst η
    have hv := he.1 le_rfl
    simp only [low,high,width_zero le_rfl,sub_zero,add_zero,mul_zero] at hv ⊢
    exact divided_eq hv.1 hv.1 (fun _ => hv.2) t
  exact divided_eq (he.2 hp).1 (he.2 hp).2 (fun h => ((hw.ordered hp).ne h).elim) t

end Corner.Prescription
