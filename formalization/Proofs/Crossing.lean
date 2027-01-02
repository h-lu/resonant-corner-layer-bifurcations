module
public import Proofs.LineEnergy

/-! Persistence of order after a crossing would contradict the energy at
infinity. The Wronskian forces a crossing for unequal center data. -/
@[expose] public noncomputable section
namespace Tangential
open Set Filter
open scoped Topology

namespace LineDeficit
variable {V u w : Line} (hu : LineDeficit V u) (hw : LineDeficit V w) (hV : IsUpper V)
include hu hw hV

lemma energy_order {a t : ℝ} (ha : 0 ≤ a) (ht : a ≤ t) (h : ∀ s ∈ Icc a t, w s ≤ u s) :
    lineEnergy V u t - lineEnergy V w t ≤ lineEnergy V u a - lineEnergy V w a := by
  rcases ht.eq_or_lt with rfl|ht
  · exact le_rfl
  obtain ⟨s,hs,he⟩ := mv_step (u := lineEnergy V u - lineEnergy V w)
    (v := fun s => -deriv V s * u s ^ 2 - -deriv V s * w s ^ 2)
    (fun s _ => (hu.dEnergy hV s).sub (hw.dEnergy hV s)) ht
  have hh := h s (Ioo_subset_Icc_self hs)
  have hm : w s ^2 ≤ u s ^2 := by nlinarith [hw.pos s]
  have hn := mul_le_mul_of_nonpos_left hm (neg_nonpos.mpr (hV.increasing s (ha.trans_lt hs.1)).le)
  exact sub_nonpos.mp (he.le.trans
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.le) (sub_nonpos.mpr hn)))

lemma no_cross {a : ℝ} (ha : 0 ≤ a) (he : u a = w a) (hde : deriv w a ≤ 0)
    (hd : deriv w a < deriv u a) (hen : lineEnergy V u a ≤ lineEnergy V w a) : False := by
  let S := {t | w t ≤ u t}
  have hclosed : IsClosed S := isClosed_le hw.diff.continuous hu.diff.continuous
  have hne : u ≠ w := by intro eq; rw [eq] at hd; exact hd.false
  have ord : ∀ t, a ≤ t → w t ≤ u t := by
    intro t ht
    refine (hclosed.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset
      (show a ∈ S from he.ge) ?_ (right_mem_Icc.mpr ht)
    intro s hs hm
    have ho : w s ≤ u s := hm (right_mem_Icc.mpr hs.1)
    rcases ho.eq_or_lt with hsu | hsu
    · have hh := hu.energy_order hw hV ha hs.1 (fun _ hx => hm hx)
      have h1 := hw.decreasing hV ha hde s hs.1
      have h2 : deriv w s < deriv u s := by
        have hn : deriv w s ≠ deriv u s := fun h => hne (hu.initial_unique hV hw hsu.symm h.symm)
        have he' : lineEnergy V u s ≤ lineEnergy V w s := by linarith
        rw [lineEnergy,lineEnergy,hsu] at he'
        exact lt_of_le_of_ne (by nlinarith) hn
      have h3 := deriv_neg_right ((hw.du s).sub (hu.du s)) (sub_neg.mpr h2)
      exact h3.mono fun x hx => by
        change w x - u x < w s - u s at hx
        exact (show w x ≤ u x by linarith)
    · exact Filter.mem_of_superset (mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt hw.diff.continuous hu.diff.continuous).mem_nhds hsu)) (fun _ h => h.le)
  have ht : Tendsto (lineEnergy V u - lineEnergy V w) atTop (𝓝 0) := by
    simpa [Pi.sub_def] using (hu.vanish_energy hV).sub (hw.vanish_energy hV)
  have hpos : ∀ s, a ≤ s → 0 ≤ lineEnergy V u s - lineEnergy V w s := by
    intro s hs
    refine le_of_tendsto ht ?_
    filter_upwards [eventually_ge_atTop s] with t hst
    exact hu.energy_order hw hV (ha.trans hs) hst (fun r hr => ord _ (hs.trans hr.1))
  have hz : ∀ s, a ≤ s → (lineEnergy V u - lineEnergy V w) s = 0 := by
    intro s hs
    exact le_antisymm ((hu.energy_order hw hV ha hs (fun r hr => ord r hr.1)).trans
      (sub_nonpos.mpr hen)) (hpos s hs)
  obtain ⟨s,hs,hsa⟩ := ((deriv_neg_right ((hw.du a).sub (hu.du a)) (sub_neg.mpr hd)).and
    (eventually_mem_nhdsWithin (a := a) (s := Ioi a))).exists
  change a < s at hsa
  change w s - u s < w a - u a at hs
  have hd0 : HasDerivAt (lineEnergy V u - lineEnergy V w) 0 s :=
    (hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq
      ((eventually_gt_nhds hsa).mono fun x hx => hz x hx.le)
  have eq := hd0.unique ((hu.dEnergy hV s).sub (hw.dEnergy hV s))
  have hh : w s ^ 2 < u s ^ 2 := by nlinarith [hw.pos s]
  have hh' := mul_lt_mul_of_neg_left hh (neg_neg_of_pos (hV.increasing s (ha.trans_lt hsa)))
  linarith

omit hw in
lemma center_nonpos : deriv u 0 ≤ 0 := by
  by_contra! hd
  have hr := hu.reflect hV
  have hs : deriv (fun t : ℝ => u (-t)) 0 = -deriv u 0 := by
    simpa [Function.comp_def] using
      ((hu.du (-0)).comp 0 (hasDerivAt_id' (0:ℝ)).neg).deriv
  refine hu.no_cross hr hV (a := 0) le_rfl (by simp)
    (by rw [hs]; linarith) (by rw [hs]; linarith) ?_
  rw [lineEnergy,lineEnergy,hs]; simp

omit hw in
lemma center : deriv u 0 = 0 := by
  have h1 := hu.center_nonpos hV
  have h2 := (hu.reflect hV).center_nonpos hV
  have hs : deriv (fun t : ℝ => u (-t)) 0 = -deriv u 0 := by
    simpa [Function.comp_def] using
      ((hu.du (-0)).comp 0 (hasDerivAt_id' (0:ℝ)).neg).deriv
  linarith


omit hV in
lemma wronskian {t : ℝ} : HasDerivAt (fun x => deriv u x*w x-deriv w x*u x)
    ((w t-u t)*u t*w t) t := by
  have h1 := ((hu.dd t).mul (hw.du t)).sub ((hw.dd t).mul (hu.du t))
  convert h1 using 1
  · ring

lemma forced_meeting (h : w 0 < u 0) : ∃ a : ℝ, 0 ≤ a ∧ u a = w a := by
  by_contra! hn
  have hm : ∀ t, 0 ≤ t → w t < u t := by
    intro t ht
    by_contra! hf
    have hc : Continuous (w-u) := hw.diff.continuous.sub hu.diff.continuous
    obtain ⟨s,hs,he⟩ := intermediate_value_Icc ht hc.continuousOn
      (show (0:ℝ) ∈ Icc ((w-u) 0) ((w-u) t) from ⟨sub_nonpos.mpr h.le,sub_nonneg.mpr hf⟩)
    exact hn s hs.1 (sub_eq_zero.mp he).symm
  let W := fun x => deriv u x*w x-deriv w x*u x
  have hl : Tendsto W atTop (𝓝 0) := by
    unfold W
    simpa using ((hu.vanish_deriv hV).mul (hw.vanish hV)).sub
      ((hw.vanish_deriv hV).mul (hu.vanish hV))
  have ha : StrictAntiOn W (Ici 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici _)
      (fun t _ => (hu.wronskian hw (t := t)).continuousAt.continuousWithinAt) ?_
    intro t ht
    change deriv (fun x => deriv u x*w x-deriv w x*u x) t < 0
    rw [(hu.wronskian hw).deriv]
    exact mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (sub_neg.mpr (hm _ (interior_subset ht))) (hu.pos _)) (hw.pos _)
  have hh := strictAnti_tendsto_pos ha hl 0 le_rfl
  simp [W,hu.center hV,hw.center hV] at hh

lemma meet_le {a : ℝ} (ha : 0 ≤ a) (he : u a = w a) : deriv u a ≤ deriv w a := by
  by_contra! h
  have hw' := hw.decreasing hV le_rfl (hw.center hV).le a ha
  have hu' := hu.decreasing hV le_rfl (hu.center hV).le a ha
  apply hu.no_cross hw hV ha he hw' h
  rw [lineEnergy,lineEnergy,he]
  nlinarith

lemma unique : u = w := by
  have meet : ∃ a, 0 ≤ a ∧ u a = w a := by
    rcases lt_trichotomy (w 0) (u 0) with hl|he|hr
    · exact hu.forced_meeting hw hV hl
    · exact ⟨0,le_rfl,he.symm⟩
    · obtain ⟨a,ha,he⟩ := hw.forced_meeting hu hV hr
      exact ⟨a,ha,he.symm⟩
  obtain ⟨a,ha,he⟩ := meet
  exact hu.initial_unique hV hw he
    (le_antisymm (hu.meet_le hw hV ha he) (hw.meet_le hu hV ha he.symm))

omit hw in
lemma even (t : ℝ) : u (-t) = u t := congrFun ((hu.reflect hV).unique hu hV) t


end LineDeficit
end Tangential
