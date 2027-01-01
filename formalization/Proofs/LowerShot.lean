module
public import Proofs.ShotEnergy

/-! Existence by separation of the open sets of crossing shots and
negative-energy shots. A large explicit initial height crosses by time one. -/
@[expose] public noncomputable section
namespace Tangential
open Set Filter
open scoped Topology

lemma deriv_neg_right {f : Line} {v t : ℝ} (hd : HasDerivAt f v t) (hv : v < 0) :
    ∀ᶠ s in 𝓝[>] t, f s < f t := by
  have he := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2
  filter_upwards [he.eventually (gt_mem_nhds hv),self_mem_nhdsWithin] with s hs hst
  change slope f t s < 0 at hs
  rw [slope_def_field,div_lt_iff₀ (sub_pos.mpr hst),zero_mul,sub_neg] at hs
  exact hs

lemma barrier_nonpos {f : Line} {a b : ℝ} (hab : a ≤ b)
    (h : Continuous f) (ha : f a ≤ 0)
    (hd : ∀ t ∈ Ico a b, f t = 0 → ∃ v, HasDerivAt f v t ∧ v < 0) : f b ≤ 0 := by
  let S := {x | f x ≤ 0}
  have hc : IsClosed (S ∩ Icc a b) := (isClosed_le h continuous_const).inter isClosed_Icc
  refine hc.Icc_subset_of_forall_mem_nhdsWithin ha ?_ (right_mem_Icc.mpr hab)
  rintro t ⟨ht,hx⟩
  rcases (show f t ≤ 0 from ht).eq_or_lt with he|he
  · obtain ⟨v,hv,hv'⟩ := hd t hx he
    exact (deriv_neg_right hv hv').mono fun s hs => hs.le.trans he.le
  · exact ((h.continuousAt (x := t)).continuousWithinAt.eventually
      (gt_mem_nhds he)).mono fun s hs => hs.le

namespace Lower
variable {V : Line} (hV : IsUpper V)

def trap := {a | ∃ t : ℝ, 0 ≤ t ∧ E hV a t < 0}

lemma open_trap : IsOpen (trap hV) := by
  rw [isOpen_iff_mem_nhds]
  rintro a ⟨t,ht,h⟩
  exact Filter.mem_of_superset ((contE hV t).continuousAt (x := a) (gt_mem_nhds h))
    fun _ hx => ⟨t,ht,hx⟩

lemma low (hb : V 0 ≤ 2) : V 0 ∈ trap hV := by
  refine ⟨0,le_rfl,?_⟩
  rw [E,energy,Shot.u_zero,Shot.v_zero,show (d V hV).speed = 0 from rfl]
  have hp := hV.pos 0
  have hz : z (V 0) ≤ 2*V 0 := by rw [ez hp.le (by linarith)]; linarith
  linarith [potential_pos (by linarith : 0 < 2*V 0) hp hz]

lemma separate (a : ℝ) (ha : a ∈ Icc (V 0) 10000) :
    a ∈ trap hV → a ∈ (d V hV).cross → False := by
  rintro ⟨t,ht,h⟩ ⟨s,hs,hu⟩
  rcases le_total t s with hts|hst
  · exact (h.not_ge ((E_nonneg_of_nonpos hV hu.le).trans (E_anti hV a ht hs hts)))
  · have hv := (d V hV).v_neg_of_nonpos hs (Or.inr ((hV.pos 0).trans_le ha.1)) hu.le
    have hm := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hst) hv.le
    have he := ((d V hV).affine hu.le hm).1
    exact h.not_ge (E_nonneg_of_nonpos hV (he.le.trans (add_nonpos hu.le hm)))

lemma accel_lower (t x : ℝ) : -100000000 ≤ (d V hV).accel t x := by
  rw [force]
  have hb : z x ≤ 10000 := clip_le (by norm_num) _
  nlinarith [nz x, mul_nonneg (hV.pos t).le (nz x)]

lemma accel_upper (t x : ℝ) (hb : V t ≤ 3) : (d V hV).accel t x ≤ 9 := by
  rw [force]
  nlinarith [sq_nonneg (z x - V t), hV.pos t]

lemma accel_high (t x : ℝ) (hb : V t ≤ 3) (hx : 5000 ≤ x) :
    (d V hV).accel t x ≤ -20000000 := by
  rw [force]
  have hm : 5000 ≤ z x := le_max_of_le_right (le_min (by norm_num) hx)
  nlinarith [mul_le_mul_of_nonneg_right hb (show 0 ≤ z x by linarith)]

lemma mv_v (a : ℝ) {s t : ℝ} (hst : s < t) :
    ∃ c ∈ Ioo s t, (d V hV).v a t - (d V hV).v a s =
      (t-s) * (d V hV).accel c ((d V hV).u a c) :=
  mv_step (v := fun c => (d V hV).accel c ((d V hV).u a c)) (fun t _ => (d V hV).dv a t) hst

lemma mv_u (a : ℝ) {s t : ℝ} (hst : s < t) :
    ∃ c ∈ Ioo s t, (d V hV).u a t - (d V hV).u a s = (t-s) * (d V hV).v a c :=
  mv_step (v := (d V hV).v a) (fun t _ => (d V hV).du a t) hst

lemma first_height {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/200) :
    5000 ≤ (d V hV).u 10000 t := by
  obtain ⟨s,hs,he⟩ := mv_u hV 10000 ht
  obtain ⟨r,hr,hf⟩ := mv_v hV 10000 hs.1
  rw [Shot.u_zero,sub_zero] at he
  rw [Shot.v_zero,show (d V hV).speed = 0 from rfl,sub_zero,sub_zero] at hf
  have h1 : -500000 ≤ (d V hV).v 10000 s := by
    rw [hf]
    nlinarith [mul_le_mul_of_nonneg_left (accel_lower hV r ((d V hV).u 10000 r)) hs.1.le,hs.2]
  nlinarith [mul_le_mul_of_nonneg_left h1 ht.le]

lemma first_speed (hb : ∀ s ∈ Icc (0:ℝ) 1, V s ≤ 3)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/200) :
    (d V hV).v 10000 t ≤ t * (-20000000) := by
  obtain ⟨s,hs,he⟩ := mv_v hV 10000 ht
  rw [Shot.v_zero,show (d V hV).speed = 0 from rfl,sub_zero,sub_zero] at he
  rw [he]
  exact mul_le_mul_of_nonneg_left (accel_high hV _ _
    (hb _ ⟨hs.1.le,by linarith [hs.2]⟩) (first_height hV hs.1 (hs.2.le.trans ht'))) ht.le

lemma high (hb : ∀ s ∈ Icc (0:ℝ) 1, V s ≤ 3) : 10000 ∈ (d V hV).cross := by
  have h0 : (0:ℝ) < 1/200 := by norm_num
  have h1 : (1:ℝ)/200 < 1 := by norm_num
  have h2 := first_speed hV hb h0 le_rfl
  obtain ⟨s,hs,he⟩ := mv_u hV 10000 h0
  rw [Shot.u_zero,sub_zero] at he
  have hh : (d V hV).u 10000 (1/200) ≤ 10000 := by
    linarith [first_speed hV hb hs.1 hs.2.le, hs.1]
  obtain ⟨r,hr,hf⟩ := mv_u hV 10000 h1
  obtain ⟨q,hq,hg⟩ := mv_v hV 10000 hr.1
  have h3 := accel_upper hV q ((d V hV).u 10000 q)
    (hb _ ⟨by linarith [hq.1],(hq.2.trans hr.2).le⟩)
  have h4 := mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr hr.1.le)
  exact ⟨1,by norm_num,by linarith [hr.2]⟩


lemma speed_strict {a : ℝ} (ha : 0 < a) (hu : ∀ t, 0 ≤ t → 0 ≤ (d V hV).u a t)
    (he : ∀ t, 0 ≤ t → 0 ≤ E hV a t) :
    ∀ t, 0 < t → (d V hV).v a t < 0 := by
  have hp := (d V hV).pos_of_nonneg (Or.inr ha) hu
  have hf : ∀ t, 0 ≤ t → (d V hV).v a t = 0 → (d V hV).accel t ((d V hV).u a t) < 0 := by
    intro t ht hv
    have hpot : potential (2*V t) ((d V hV).u a t) ≤ 0 := by
      have h := he t ht
      rw [E,energy,hv] at h
      linarith
    have hvp : 0 < 2*V t := by linarith [hV.pos t]
    have hh : 2*V t < z ((d V hV).u a t) :=
      lt_of_not_ge (fun h => (potential_pos hvp (hp t ht) h).not_ge hpot)
    rw [force]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hh) (hvp.trans hh)
  have hn : ∀ t, 0 ≤ t → (d V hV).v a t ≤ 0 := by
    intro t ht
    refine barrier_nonpos ht ((d V hV).differential_v a).continuous
      (by rw [Shot.v_zero]; exact le_rfl) ?_
    exact fun s hs h => ⟨_, (d V hV).dv a s, hf s hs.1 h⟩
  intro t ht
  refine (hn _ ht.le).lt_of_ne fun hz => ?_
  have hm : IsLocalMax ((d V hV).v a) t :=
    (eventually_gt_nhds ht).mono fun s hs => (hn s hs.le).trans hz.ge
  exact (hf t ht.le hz).ne (hm.hasDerivAt_eq_zero ((d V hV).dv a t))

include hV in
theorem half_line (hb : ∀ t, V t ≤ |t| + 2) : ∃ u v : Line,
    v 0 = 0 ∧ (∀ t, 0 ≤ t → 0 < u t ∧ u t ≤ 10000) ∧ (∀ t, 0 < t → v t < 0) ∧
    (∀ t, 0 ≤ t → HasDerivAt u (v t) t) ∧
    ∀ t, 0 ≤ t → HasDerivAt v ((2*V t-u t)*u t) t := by
  have h0 : V 0 ≤ 2 := by simpa using hb 0
  have h1 : ∀ s ∈ Icc (0:ℝ) 1, V s ≤ 3 := by
    intro s hs
    have hh := hb s
    rw [abs_of_nonneg hs.1] at hh
    linarith [hs.2]
  obtain ⟨a,ha,he,hu⟩ := shooting_interval (show V 0 ≤ 10000 by linarith)
    (trap hV) (d V hV).cross (open_trap hV) (d V hV).open_cross (low hV h0) (high hV h1)
    (separate hV)
  have ha' := (hV.pos 0).trans_le ha.1
  have hn : ∀ t, 0 ≤ t → 0 ≤ (d V hV).u a t :=
    fun t ht => le_of_not_gt fun h => hu ⟨t,ht,h⟩
  have hp := (d V hV).pos_of_nonneg (Or.inr ha') hn
  have hv := speed_strict hV ha' hn (fun t ht => le_of_not_gt fun h => he ⟨t,ht,h⟩)
  have hr : ∀ t, 0 ≤ t → (d V hV).u a t ≤ 10000 := by
    intro t ht
    rcases ht.eq_or_lt with rfl | ht
    · rw [Shot.u_zero]; exact ha.2
    obtain ⟨s,hs,hs'⟩ := mv_u hV a ht
    rw [Shot.u_zero,sub_zero] at hs'
    linarith [mul_neg_of_pos_of_neg ht (hv s hs.1),ha.2]
  refine ⟨_,_,(d V hV).v_zero a,fun t ht => ⟨hp t ht,hr t ht⟩,hv,
    fun t _ => (d V hV).du a t,fun t ht => ?_⟩
  have h := (d V hV).dv a t
  rwa [force,ez (hp t ht).le (hr t ht)] at h


end Lower
end Tangential
