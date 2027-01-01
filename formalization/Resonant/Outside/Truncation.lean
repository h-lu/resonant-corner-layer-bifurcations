module
public import Resonant.Outside.Form
public import Resonant.Outside.Variation

/-! A level iteration using only the L³ embedding. This gives an
essential bound on the extremizer in every subcritical dimension. -/
@[expose] public noncomputable section
namespace Corner.Outside
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti Physical
open scoped ContDiff RealInnerProductSpace ENNReal NNReal
set_option autoImplicit false
variable {N : ℕ} {d : Data N} {hd : Geometry d} {h : ℝ} {u v : Field N}
variable {z w : Space hd} {F : Field N}
set_option maxHeartbeats 900000

def threshold (R : ℝ) (n : ℕ) := 2*R - R/2^n
variable {R : ℝ}

lemma threshold_pos (hR : 0 ≤ R) (n) : 0 ≤ threshold R n := by
  unfold threshold
  linarith [div_le_self hR (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := n))]

lemma threshold_estimate (hR : 0 ≤ R) (n : ℕ) (x : ℝ) :
    x^2 * max (x - threshold R (n+1)) 0 ≤ 16*4^n * (max (x-threshold R n) 0)^3 := by
  have ha := threshold_pos hR n
  have he : 2^(n+2)*(threshold R (n+1)-threshold R n) = 2*R := by
    unfold threshold; rw [pow_add,pow_succ]; field_simp; ring
  have hp : (1:ℝ) ≤ 2^(n+2) := one_le_pow₀ (by norm_num)
  have hd : threshold R n ≤ threshold R (n+1) := by
    apply sub_nonneg.mp
    exact nonneg_of_mul_nonneg_right (by rw [he]; positivity) (by positivity)
  rcases le_total x (threshold R (n+1)) with hx|hx
  · rw [max_eq_right (sub_nonpos.mpr hx),mul_zero]
    positivity
  rw [max_eq_left (sub_nonneg.mpr hx),max_eq_left (sub_nonneg.mpr (hd.trans hx))]
  have hx' : x ≤ 2^(n+2)*(x-threshold R n) := by
    have hl : threshold R (n+1) ≤ 2*R := sub_le_self _ (by positivity)
    linarith [mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr hx)]
  have hu : ((2:ℝ)^(n+2)) ^ (2:ℕ) = 16*4^n := by
    rw [pow_add,mul_pow,← pow_mul,mul_comm n,pow_mul]
    norm_num; ring
  have hv := pow_le_pow_left₀ (ha.trans (hd.trans hx)) hx' 2
  rw [mul_pow,hu] at hv
  refine (mul_le_mul hv (sub_le_sub_left hd x) (sub_nonneg.mpr hx) (by positivity)).trans_eq ?_
  ring

lemma iteration {Y : ℕ → ℝ} {C Z : ℝ} (hc : 0 < C) (hnn : ∀ n, 0 ≤ Y n) (hz : ∀ n, Z ≤ Y n)
    (h : ∀ n, Y (n+1)^2 ≤ C*4^n * Y n^3)
    (h₀ : Y 0 ≤ 1/(16*C)) : Z ≤ 0 := by
  have hs (n) : Y n ≤ 1/(16*C)*(1/4)^n := by
    induction n with
    | zero => simpa using h₀
    | succ n ih =>
      have hp : C * 4^n * Y n ≤ 1/16 := by
        refine (mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ C*4^n)).trans_eq ?_
        rw [one_div (4:ℝ),inv_pow]
        field_simp
      have hn : Y (n+1)^2 ≤ (1/4*Y n)^2 := by
        linarith only [h n,mul_le_mul_of_nonneg_right hp (sq_nonneg (Y n))]
      have hy := hnn n
      · rw [pow_succ,← mul_assoc,mul_comm _ (1/4)]
        exact (le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity) hn).trans
          (mul_le_mul_of_nonneg_left ih (by norm_num))
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4)
    (by norm_num)).const_mul (1/(16*C))
  rw [mul_zero] at hl
  exact ge_of_tendsto hl (Eventually.of_forall fun n => (hz n).trans (hs n))

namespace Embedding
variable (T : Embedding hd)

lemma estimate (e : Energy (Space hd)) :
    ∃ C > 0, ∀ z, ‖T.L z‖^2 ≤ C * e.Q z z := by
  obtain ⟨c,hc,H⟩ := e.lower
  refine ⟨(‖T.L‖^2+1)/c,by positivity,fun z => ?_⟩
  have h := pow_le_pow_left₀ (norm_nonneg _) (T.L.le_opNorm z) 2
  rw [mul_pow] at h
  rw [div_mul_eq_mul_div,le_div_iff₀ hc]
  nlinarith only [mul_le_mul_of_nonneg_right h hc.le,
    mul_le_mul_of_nonneg_left (H z) (sq_nonneg ‖T.L‖),e.nonneg z]

lemma cut_ae {a : ℝ} (ha : 0 ≤ a) (z : Space hd) :
    ⇑(T.L (cut ha z)) =ᵐ[volume.restrict d.Ω] fun x => max (J hd z x - a) 0 :=
  (T.ae _).trans (cut_value ha z)

lemma cut_norm {a : ℝ} (ha : 0 ≤ a) (z : Space hd) :
    ‖T.L (cut ha z)‖^3 = ∫ x in d.Ω, max (J hd z x - a) 0 ^ 3 := by
  rw [norm_cube]
  apply integral_congr_ae
  filter_upwards [T.cut_ae ha z] with x hx
  rw [hx,abs_of_nonneg (le_max_right ..)]

lemma cut_mono {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ≤ b) (z : Space hd) :
    ‖T.L (cut hb z)‖ ≤ ‖T.L (cut ha z)‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [T.cut_ae ha z,T.cut_ae hb z] with x hx hy
  rw [hx,hy,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (le_max_right ..),abs_of_nonneg (le_max_right ..)]
  exact max_le_max (sub_le_sub_left h _) le_rfl

include T in
lemma int_cut {a : ℝ} (ha : 0 ≤ a) (z : Space hd) :
    Integrable (fun x => max (J hd z x - a) 0 ^ 3) (volume.restrict d.Ω) :=
  (int_cube (T.mem (cut ha z))).congr ((cut_value ha z).mono fun _ hx => congrArg (·^3) hx)

lemma small_cut (z : Space hd) (ε : ℝ) (he : 0 < ε) :
    ∃ R : ℝ, ∃ hR : 0 ≤ R, ‖T.L (cut hR z)‖ ≤ ε := by
  have ht := tendsto_integral_of_dominated_convergence (μ := volume.restrict d.Ω)
    (F := fun n x => max (J hd z x - (n:ℝ)) 0 ^ 3) (f := fun _ => (0:ℝ))
    (fun x => |J hd z x|^3)
    (fun n => (T.int_cut (Nat.cast_nonneg n) z).aestronglyMeasurable) (int_abs_cube (T.mem _))
    (by
      intro n
      filter_upwards with x
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (le_max_right ..) (max_le
        ((sub_le_self _ (by positivity)).trans (le_abs_self _)) (abs_nonneg _)) _)
    (by
      filter_upwards with x
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (J hd z x))] with n hn
      rw [max_eq_right (sub_nonpos.mpr hn),zero_pow (by decide : (3:ℕ) ≠ 0)])
  rw [integral_zero] at ht
  obtain ⟨n,hn⟩ := (ht.eventually_lt_const (pow_pos he 3)).exists
  refine ⟨n,Nat.cast_nonneg _,le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) he.le ?_⟩
  rw [T.cut_norm]; exact hn.le

end Embedding
end Corner.Outside
