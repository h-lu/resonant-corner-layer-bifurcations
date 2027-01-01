module
public import Resonant.Away.Estimates
public import Resonant.Away.Gap
public import Resonant.Zoom.Converse
public import Resonant.Profiles

@[expose] public noncomputable section
namespace Corner.Away
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}

open Physical Nonlinear Folds Reduce
variable {U : Family N} {D' : Set (E N)} {a L' : ℝ} {V₀ : Normal}


lemma upper_pos (hv : Calibrated V₀) (s : ℝ) : 0 < V₀.upper s := by
  have hv' := hv.2.2.2.1
  obtain ⟨_,he,hm,_⟩ := hv.laws.2.2.2.1 _ hv.2.1
  have h (t : ℝ) (ht : 0 < t) : 0 < V₀.upper t := by
    have hp : ∀ᶠ z in 𝓝[>] (0:ℝ), 0 < V₀.upper z :=
      (hv.2.1.1.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
        (Ioi_mem_nhds hv')
    obtain ⟨z,hz,hz',hzt⟩ := (hp.and (eventually_mem_nhdsWithin.and
      (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds ht)))).exists
    exact hz.trans (hm hz' ht hzt)
  rcases lt_trichotomy s 0 with hn|rfl|hp
  · rw [← he s]; exact h _ (neg_pos.mpr hn)
  · exact hv'
  exact h s hp

lemma upper_bound (hd : Geometry d) (hv : Calibrated V₀)
    (hr : Reference V₀ d ∅ U) (hL : 0 < L') :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ d.closed, t ^ L' < Z d U t x := by
  by_contra! he
  obtain ⟨h,ht,ha⟩ := exists_seq_forall_of_frequently he
  choose x hx hbad using ha
  let l := Ultrafilter.of (atTop : Filter ℕ)
  have hh := ht.mono_left (Ultrafilter.of_le _)
  let R : Regime ℕ := ⟨l,h,hh⟩
  obtain ⟨c,hc,C,_,hw⟩ := hr.2.2.1
  have hl : Zoom.Limited l (fun i => d.q (x i)/h i) := by
    refine ⟨(1+C)/c,?_⟩
    filter_upwards [hh.eventually hw,R.scale] with i hi hp
    change 0 < h i ∧ h i ≤ 1 at hp
    rw [abs_div,abs_of_pos hp.1,le_div_iff₀ hc]
    have he := (hi _ (hx i)).1.trans (hbad i)
    rw [weight] at he
    linarith only [he,Real.rpow_le_one hp.1.le hp.2 hL.le,hc]
  obtain ⟨b,y,r,s,V,hs,hxy⟩ := Zoom.central_scale hd hh (Eventually.of_forall hx) hl
  have hw' := V.reference_at hr hs
  have h0 : W₀ V₀ d ∅ y s ≤ 0 := by
    have he : Tendsto (fun i => (h i ^ L')/2) l (𝓝 0) := by
      simpa only [zero_div] using (R.rpow hL).div_const 2
    apply le_of_tendsto_of_tendsto hw' he
    filter_upwards [hxy] with i hi
    rw [← hi,Pi.sub_apply]
    have h := hbad i
    rw [Z,mul_div_assoc] at h
    linarith
  have hy := hd.positive y V.base
  simp only [W₀,Set.not_nonempty_empty,false_and,ite_false] at h0
  exact (mul_pos (Real.rpow_pos_of_pos hy _) (upper_pos hv _)).not_ge h0


lemma mode_peak {φ ψ : Field N} {e : ℝ} (hd : Geometry d)
    (hψ : Mode d h φ e ψ) :
    ∃ x ∈ d.closed, ψ x ≠ 0 ∧ ψ x * Lap ψ x ≤ 0 := by
  obtain ⟨x,hx⟩ := hd.interior_nonempty
  obtain ⟨y,hy,hm⟩ := hd.compact.exists_isMaxOn ⟨x,subset_closure hx⟩ (classical_cont hψ.1).abs
  refine ⟨y,hy,?_,Zoom.peak_product hd hy hψ.1 fun z hz => hm hz⟩
  intro he
  have hz : Pairing d ψ ψ = 0 := by
    have ha : (fun x => ψ x * ψ x) =ᵐ[volume.restrict d.Ω] 0 := by
      filter_upwards [ae_restrict_mem hd.isOpen.measurableSet] with z hz
      have hl : |ψ z| ≤ |ψ y| := hm (subset_closure hz)
      rw [he,abs_zero,abs_nonpos_iff] at hl
      simp [hl]
    exact (integral_congr_ae ha).trans (integral_zero ..)
  exact one_ne_zero (hψ.2.1.symm.trans hz)

lemma gap_of_potential (hd : Geometry d) (hh : 0 < h) (hu : ClassicalField d (U h))
    (hb : ∀ x ∈ d.closed, a < Z d U h x) : Gap d h (U h) a := by
  rintro e ⟨ψ,hψ⟩
  obtain ⟨x,hx,hx',hl⟩ := mode_peak hd hψ
  have he : P d h (U h) ψ x = e * ψ x := by
    apply eq_closed hd (cont_P ⟨d,hd⟩ h hu hψ.1) (continuousOn_const.mul (classical_cont hψ.1)) _ hx
    exact (ae_restrict_mem hd.isOpen.measurableSet).mono fun z hz => hψ.2.2 z hz
  rw [P,div_eq_iff hh.ne',Lin] at he
  refine (hb x hx).trans_le (le_trans ?_ (le_abs_self e))
  rw [Z,div_le_iff₀ hh]
  apply le_of_mul_le_mul_right _ (sq_pos_of_ne_zero hx')
  linarith only [congrArg (fun z => z * ψ x) he,
    mul_nonpos_of_nonneg_of_nonpos (pow_pos hh 3).le hl]

lemma upper_gap (hd : Geometry d) (hv : Calibrated V₀)
    (hr : Reference V₀ d ∅ U) (hL : 0 < L') :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Gap d t (U t) (t^L') := by
  filter_upwards [eventually_mem_nhdsWithin,Zoom.smoothN hr.1,upper_bound hd hv hr hL]
    with t ht hs hu
  exact gap_of_potential hd ht hs.1 hu

end Corner.Away
