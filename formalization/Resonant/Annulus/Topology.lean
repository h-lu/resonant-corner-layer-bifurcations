module
public import Resonant.Annulus.Series
@[expose] public noncomputable section
namespace Corner.Annulus
open Set Filter Topology Metric
open scoped ContDiff Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 400000
variable {N : ℕ} {d : Data N} {D : Set (E N)} {x y : E N}
  {v : Normal} {p : Pulses N} {U V : Family N} {g f φ ψ : Field N} {χ χ₁ χ₂ : Line}
  {i j n k J : ℕ} {a b c ρ r s t h C L γ ε K P : ℝ}
  {H : ℕ → ℝ} {Y : Set (Field N)} {u w : Controls}

def change (p : Pulses N) (u : Controls) (k i : ℕ) (w : Controls) :=
  |(w i).1 - (u i).1| * peak k (left p i) + |(w i).2 - (u i).2| * peak k (right p i)

namespace Terms
variable (q : Terms p)
include q

lemma change_le (hu : Box u) (hw : Box w) (k i : ℕ) :
    ‖change p u k i w‖ ≤ 2 * weight p k i := by
  have h₁ := peak_pos (q.one i) k
  have h₂ := peak_pos (q.two i) k
  rw [change,Real.norm_of_nonneg (by positivity),weight,mul_add]
  have h (x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x-y| ≤ 2 :=
    (abs_sub ..).trans ((add_le_add hx hy).trans_eq (by norm_num))
  exact add_le_add (mul_le_mul_of_nonneg_right (h _ _ (hw i).1 (hu i).1) h₁)
    (mul_le_mul_of_nonneg_right (h _ _ (hw i).2 (hu i).2) h₂)

lemma difference (hu : Box u) (hw : Box w) (k : ℕ) (x : E N) :
    ‖iteratedFDeriv ℝ k (total p w - total p u) x‖ ≤ ∑' i, change p u k i w := by
  have hj (s) (hs : Box s) : Summable fun i => iteratedFDeriv ℝ k (p.term s i) x :=
    .of_norm_bounded (q.bound k) fun i => q.estimate k i x hs
  rw [iteratedFDeriv_sub_apply ((q.smooth hw).contDiffAt.of_le (by simp))
    ((q.smooth hu).contDiffAt.of_le (by simp)),q.full_jet hw,q.full_jet hu,
    ← (hj w hw).tsum_sub (hj u hu)]
  apply sum_est (.of_norm_bounded ((q.bound k).mul_left 2) (q.change_le hu hw k))
  intro i
  rw [q.jet w,q.jet u,add_sub_add_comm,← sub_smul,← sub_smul]
  apply (norm_add_le ..).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  exact add_le_add (mul_le_mul_of_nonneg_left (peak_bound (q.one i) k x) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (peak_bound (q.two i) k x) (abs_nonneg _))

lemma continuous (d : Data N) (hu : Box u) (k : ℕ) (he : 0 < ε) :
    ∀ᶠ w in 𝓝 u, Box w → Close d k ε (p.dataAt d w).p (p.dataAt d u).p := by
  have h (j : ℕ) : ∀ᶠ w in 𝓝 u, Box w → (∑' i, change p u j i w) < ε := by
    have hc : ContinuousOn (fun w => ∑' i, change p u j i w) Pulse.cubeSet :=
      continuousOn_tsum (fun i => by unfold change; fun_prop) ((q.bound j).mul_left 2)
        (fun i w hw => q.change_le hu hw j i)
    have h₀ : (∑' i, change p u j i u) = 0 := by simp [change]
    exact eventually_nhdsWithin_iff.mp ((hc u hu).eventually (gt_mem_nhds (h₀.trans_lt he)))
  filter_upwards [(eventually_all_finite (finite_Iic k)).mpr (fun j _ => h j)]
    with w hw hbox j hj x _
  rw [final_mean,final_mean,add_sub_add_left_eq_sub]
  exact (q.difference hu hbox j x).trans_lt (hw j hj hbox)

lemma approximate (d : Data N) (k : ℕ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ u, Box u → Close d k ε (p.earlier d u n).p (p.dataAt d u).p := by
  have h := (eventually_all_finite (finite_Iic k)).mpr fun j _ =>
    (q.rest_zero j).eventually (gt_mem_nhds he)
  filter_upwards [h] with n hn u hu j hj x _
  rw [← neg_sub, diff_mean,iteratedFDeriv_neg_apply,norm_neg]
  exact (q.tail_jet hu j n x).trans_lt (hn j hj)

end Terms

end Corner.Annulus
