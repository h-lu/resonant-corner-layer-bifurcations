module
public import Proofs.Shooting

/-! Selection of a bounded matched solution on the positive half-line. -/
@[expose] public noncomputable section
namespace Tangential
open Set Filter
open scoped Topology

lemma shooting_interval {l r : ℝ} (hlr : l ≤ r) (A B : Set ℝ)
    (ha : IsOpen A) (hb : IsOpen B) (hl : l ∈ A) (hr : r ∈ B)
    (hd : ∀ a ∈ Icc l r, a ∈ A → a ∈ B → False) :
    ∃ a ∈ Icc l r, a ∉ A ∧ a ∉ B := by
  by_contra! hf
  have hc : Icc l r ⊆ A ∪ B := fun a ha => or_iff_not_imp_left.mpr (hf a ha)
  obtain ⟨a,ham,haa,hab⟩ := isPreconnected_Icc A B ha hb hc
    ⟨l,left_mem_Icc.mpr hlr,hl⟩ ⟨r,right_mem_Icc.mpr hlr,hr⟩
  exact hd a ham haa hab

def Shot.cross (d : Shot) := {a | ∃ t : ℝ, 0 ≤ t ∧ d.u a t < 0}

lemma Shot.open_cross (d : Shot) : IsOpen d.cross := by
  rw [isOpen_iff_mem_nhds]
  rintro a ⟨t,ht,hu⟩
  have hc : Continuous (fun r => d.u r t) := d.cont_u.comp (continuous_id.prodMk continuous_const)
  exact Filter.mem_of_superset (hc.continuousAt (x := a) (gt_mem_nhds hu))
    fun _ hx => ⟨t,ht,hx⟩

namespace Upper

def d : Shot := ⟨fun t => 2*t, by fun_prop, 1, 2, by norm_num, -1⟩

lemma v_mono (a : ℝ) : MonotoneOn (d.v a) (Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici _) (d.differential_v a).continuous.continuousOn
    (d.differential_v a).differentiableOn fun t ht => ?_
  rw [(d.dv _ _).deriv]
  have ht' : 0 ≤ t := interior_subset ht
  exact mul_nonneg (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ht')
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 1) (clip_nonneg _ _))) (clip_nonneg _ _)

def rise := {a | ∃ t : ℝ, 0 ≤ t ∧ 0 < d.v a t}

lemma open_rise : IsOpen rise := by
  rw [isOpen_iff_mem_nhds]
  rintro a ⟨t,ht,hv⟩
  have hc : Continuous (fun r => d.v r t) := d.cont_v.comp (continuous_id.prodMk continuous_const)
  exact Filter.mem_of_superset (hc.continuousAt (x := a) (lt_mem_nhds hv))
    fun _ hx => ⟨t,ht,hx⟩

lemma high : 2 ∈ rise := by
  refine ⟨1,by norm_num,?_⟩
  obtain ⟨s,hs,he⟩ := mv_step (v := fun t => d.accel t (d.u 2 t)) (a := 0) (b := 1)
    (fun t _ => d.dv 2 t) (by norm_num)
  obtain ⟨r,hr,hf⟩ := mv_step (v := d.v 2) (fun t _ => d.du 2 t) hs.1
  have hv : -1 ≤ d.v 2 r := by
    have h := v_mono 2 (self_mem_Ici) (mem_Ici.mpr hr.1.le) hr.1.le
    rw [d.v_zero] at h
    exact h
  rw [d.u_zero] at hf
  have h1 : 1 < d.u 2 s := by nlinarith [hs.1,hs.2]
  have hh : 1 < clip 2 (d.u 2 s) := lt_max_of_lt_right (lt_min (by norm_num) h1)
  rw [d.v_zero,sub_zero,one_mul] at he
  change d.v 2 1 - (-1) = (2*s + 1*clip 2 (d.u 2 s))*clip 2 (d.u 2 s) at he
  nlinarith [hs.1]

lemma separate (a : ℝ) (_ : a ∈ Icc (-1) 2) : a ∈ d.cross → a ∈ rise → False := by
  rintro ⟨t,ht,hu⟩ ⟨s,hs,hv⟩
  have h : d.v a t < 0 := d.v_neg_of_nonpos ht (Or.inl (by norm_num [d])) hu.le
  rcases le_total s t with hst | hst
  · exact (not_le.mpr (h.trans hv)) (v_mono a hs ht hst)
  · have he := d.affine hu.le (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hst) h.le)
    exact (h.trans hv).ne he.2.symm

theorem half_line : ∃ u v : Line,
    v 0 = -1 ∧ (∀ t, 0 ≤ t → 0 < u t ∧ u t ≤ 2) ∧
    (∀ t, 0 ≤ t → HasDerivAt u (v t) t) ∧
    ∀ t, 0 ≤ t → HasDerivAt v ((2*t+u t)*u t) t := by
  obtain ⟨a,ha,hu,hv⟩ := shooting_interval (by norm_num : (-1:ℝ) ≤ 2) d.cross rise
    d.open_cross open_rise ⟨0,le_rfl,by simp⟩ high separate
  have hp := d.pos_of_nonneg (a := a) (Or.inl (by norm_num [d]))
    (fun t ht => le_of_not_gt fun h => hu ⟨t,ht,h⟩)
  have hm : AntitoneOn (d.u a) (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _) (d.differential a).continuous.continuousOn
      (d.differential a).differentiableOn (fun t ht => ?_)
    rw [(d.du _ _).deriv]
    exact le_of_not_gt fun h => hv ⟨t,interior_subset ht,h⟩
  have hb : ∀ t, 0 ≤ t → d.u a t ≤ 2 := by
    intro t ht
    have h := hm self_mem_Ici (mem_Ici.mpr ht) ht
    rw [d.u_zero] at h
    exact h.trans ha.2
  refine ⟨d.u a,d.v a,d.v_zero _,fun t ht => ⟨hp _ ht,hb _ ht⟩, fun t _ => d.du _ _,?_⟩
  intro t ht
  have h := d.dv a t
  change HasDerivAt _ ((2*t + 1*clip 2 (d.u a t))*clip 2 (d.u a t)) t at h
  rwa [clip_eq (hp _ ht).le (hb _ ht),one_mul] at h

end Upper
end Tangential

