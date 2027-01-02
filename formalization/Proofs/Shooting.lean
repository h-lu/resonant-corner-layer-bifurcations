module
public import Proofs.Flow

/-! Linear plus quadratic force with a cutoff on the scalar dependent variable.
Both line profiles will be obtained from trajectories that stay inside the cutoff. -/
@[expose] public noncomputable section
namespace Tangential
open Set Filter
open scoped NNReal Topology

def clip (R u : ℝ) := max 0 (min R u)

lemma clip_nonneg (R u : ℝ) : 0 ≤ clip R u := le_max_left _ _
lemma clip_le {R : ℝ} (hR : 0 ≤ R) (u : ℝ) : clip R u ≤ R :=
  max_le hR (min_le_left _ _)
lemma clip_of_nonpos (R : ℝ) {u : ℝ} (hu : u ≤ 0) : clip R u = 0 :=
  max_eq_left ((min_le_right _ _).trans hu)
lemma clip_eq {u R : ℝ} (h : 0 ≤ u) (hr : u ≤ R) : clip R u = u := by
  rw [clip, min_eq_right hr, max_eq_right h]
lemma clip_lip (R u v : ℝ) : |clip R u - clip R v| ≤ |u - v| := by
  have hh : LipschitzWith 1 (clip R) := by
    unfold clip; simpa using (LipschitzWith.const (α := ℝ) (0:ℝ)).max
      ((LipschitzWith.const R).min LipschitzWith.id)
  simpa [Real.dist_eq] using hh.dist_le_mul u v

structure Shot where
  P : Line
  hc : Continuous P
  b : ℝ
  R : ℝ
  hR : 0 ≤ R
  speed : ℝ

namespace Shot
variable (d : Shot)

def accel (t u : ℝ) := (d.P t + d.b * clip d.R u) * clip d.R u
def field (t : ℝ) (x : Pt) : Pt := (x.2, d.accel t x.1)

lemma lip : LocalLipTime d.field := by
  refine ⟨fun x => continuous_const.prodMk ((d.hc.add continuous_const).mul continuous_const), ?_⟩
  intro T
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (d.hc.continuousOn (s := Icc (-|T|) |T|))
  let M := |C| + |d.b| * (d.R+d.R)
  have hR := d.hR
  have hM : 0 ≤ M := by unfold M; positivity
  refine ⟨⟨1+M, by positivity⟩, fun t ht => LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  change dist (x.2, d.accel t x.1) (y.2, d.accel t y.1) ≤ (1+M) * dist x y
  rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
  refine max_le ?_ ?_
  · exact (le_max_right _ _).trans (le_mul_of_one_le_left
      (le_trans (abs_nonneg _) (le_max_left _ _)) (by linarith))
  · have hp : |d.P t| ≤ |C| := by
      rw [← Real.norm_eq_abs]; exact (hC t ht).trans (le_abs_self _)
    have hm : |d.P t + d.b * (clip d.R x.1 + clip d.R y.1)| ≤ 1+M := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (add_nonneg (clip_nonneg _ _) (clip_nonneg _ _))]
      unfold M
      exact (add_le_add hp (mul_le_mul_of_nonneg_left
        (add_le_add (clip_le hR _) (clip_le hR _)) (abs_nonneg _))).trans (by linarith)
    rw [show d.accel t x.1 - d.accel t y.1 =
        (d.P t + d.b * (clip d.R x.1 + clip d.R y.1)) * (clip d.R x.1 - clip d.R y.1)
          by unfold accel; ring, abs_mul]
    exact mul_le_mul hm ((clip_lip _ _ _).trans (le_max_left _ _)) (abs_nonneg _) (by positivity)

def u (a t : ℝ) := (d.lip.solve (a,d.speed) t).1
def v (a t : ℝ) := (d.lip.solve (a,d.speed) t).2

@[simp] lemma u_zero (a : ℝ) : d.u a 0 = a := by simp [u]
@[simp] lemma v_zero (a : ℝ) : d.v a 0 = d.speed := by simp [v]

lemma du (a t : ℝ) : HasDerivAt (d.u a) (d.v a t) t :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (d.lip.solve_deriv (a,d.speed) t)
lemma dv (a t : ℝ) : HasDerivAt (d.v a) (d.accel t (d.u a t)) t :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (d.lip.solve_deriv (a,d.speed) t)

lemma cont_u : Continuous (fun p : Pt => d.u p.1 p.2) :=
  d.lip.solve_cont.fst.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)
lemma cont_v : Continuous (fun p : Pt => d.v p.1 p.2) :=
  d.lip.solve_cont.snd.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)

lemma stationary {a t : ℝ} (hu : d.u a t ≤ 0) (hv : d.v a t = 0) :
    a = d.u a t ∧ d.speed = 0 := by
  let y : ℝ → Pt := fun _ => (d.u a t, 0)
  have hy : ∀ s ∈ (univ : Set ℝ), HasDerivAt y (d.field s (y s)) s := by
    intro s _
    have he : d.field s (y s) = 0 := by
      simp [field, accel, y, clip_of_nonpos _ hu, Prod.mk_zero_zero]
    rw [he]
    exact hasDerivAt_const _ _
  have he : d.lip.solve (a,d.speed) t = y t := Prod.ext rfl hv
  have hg := d.lip.unique ordConnected_univ (fun s _ => d.lip.solve_deriv _ s) hy
    (mem_univ _) he (mem_univ 0)
  rw [LocalLipTime.solve_zero] at hg
  exact ⟨congrArg Prod.fst hg,congrArg Prod.snd hg⟩


lemma affine {a t s : ℝ} (h : d.u a t ≤ 0) (hs : (s-t) * d.v a t ≤ 0) :
    d.u a s = d.u a t + (s-t)*d.v a t ∧ d.v a s = d.v a t := by
  let y : ℝ → Pt := fun r => (d.u a t + (r-t)*d.v a t, d.v a t)
  have hn : ∀ r ∈ uIcc t s, (r-t) * d.v a t ≤ 0 := by
    intro r hr
    rcases le_total t s with hts | hts
    · rw [uIcc_of_le hts] at hr
      rcases hts.eq_or_lt with he|he
      · rw [show r = t by linarith [hr.1,hr.2]]; simp
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hr.1)
        (nonpos_of_mul_nonpos_right hs (sub_pos.mpr he))
    · rw [uIcc_of_ge hts] at hr
      rcases hts.eq_or_lt with he|he
      · rw [show r = t by linarith [hr.1,hr.2]]; simp
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr.2)
        (by by_contra! hn; exact (not_lt.mpr hs) (mul_pos_of_neg_of_neg (sub_neg.mpr he) hn))
  have hy : ∀ r ∈ uIcc t s, HasDerivAt y (d.field r (y r)) r := by
    intro r hr
    have he : d.field r (y r) = (d.v a t,0) := by
      simp [field, accel, y, clip_of_nonpos _ (add_nonpos h (hn r hr))]
    rw [he]
    have hd := (((hasDerivAt_id' r).sub_const t).mul_const (d.v a t)).const_add (d.u a t)
    rw [one_mul] at hd
    exact hd.prodMk (hasDerivAt_const _ _)
  have he : d.lip.solve (a,d.speed) t = y t := by simp [y,u,v]
  have hg := d.lip.unique ordConnected_uIcc (fun r _ => d.lip.solve_deriv _ r) hy
    left_mem_uIcc he right_mem_uIcc
  have hg2 := congrArg Prod.snd hg
  exact ⟨congrArg Prod.fst hg,hg2⟩

lemma v_neg_of_nonpos {a t : ℝ} (ht : 0 ≤ t) (hs : d.speed < 0 ∨ 0 < a)
    (hu : d.u a t ≤ 0) : d.v a t < 0 := by
  by_contra! hv
  obtain ⟨h1,h2⟩ := d.affine hu
    (mul_nonpos_of_nonpos_of_nonneg (show 0-t ≤ 0 by linarith) hv)
  rw [d.u_zero] at h1
  rw [d.v_zero] at h2
  rcases hs with h|h
  · linarith
  · nlinarith

lemma pos_of_nonneg {a : ℝ} (hs : d.speed < 0 ∨ 0 < a)
    (hu : ∀ t, 0 ≤ t → 0 ≤ d.u a t) (t : ℝ) (ht : 0 ≤ t) : 0 < d.u a t := by
  by_contra! h
  have hv := d.v_neg_of_nonpos ht hs h
  have hh := d.affine h
    (mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ t+1-t by linarith) hv.le)
  nlinarith [hh.1,hu (t+1) (by linarith)]

lemma differential (a : ℝ) : Differentiable ℝ (d.u a) :=
  fun t => (d.du a t).differentiableAt

lemma differential_v (a : ℝ) : Differentiable ℝ (d.v a) :=
  fun t => (d.dv a t).differentiableAt

end Shot

lemma mv_step {u v : Line} {a b : ℝ} (hd : ∀ t ∈ Icc a b, HasDerivAt u (v t) t)
    (hab : a < b) : ∃ c ∈ Ioo a b, u b - u a = (b-a) * v c := by
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope u v hab
    (fun x hx => (hd _ hx).continuousAt.continuousWithinAt)
    (fun x hx => hd _ (Ioo_subset_Icc_self hx))
  exact ⟨c,hc,by rw [he, mul_div_cancel₀ _ (sub_ne_zero.mpr hab.ne')]⟩

end Tangential
