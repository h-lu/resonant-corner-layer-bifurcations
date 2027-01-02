module
public import Resonant.NormalTail

/-! Entire matched profiles and their normalized spectral data. -/
public noncomputable section
namespace Corner
open Set MeasureTheory Filter Topology
open scoped ContDiff
set_option autoImplicit false

variable {V f g : Line} {a b : ℝ}

lemma Matched.transfer (h : Matched V) : Tangential.MatchedLine V := by
  obtain ⟨hs,he,B,_,hb⟩ := h
  exact ⟨hs,by simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using he,B,hb⟩

lemma matched_of_transfer (h : Tangential.MatchedLine V) : Matched V := by
  obtain ⟨hs,he,B,hb⟩ := h
  exact ⟨hs,by simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using he,
    |B|+1,by positivity,fun t => (hb t).trans ((le_abs_self B).trans (by linarith))⟩

lemma Matched.smooth (h : Matched V) : ContDiff ℝ ∞ V := h.transfer.smooth

lemma LineMode.mem (h : LineMode V a f) : MemLp f 2 volume :=
  (memLp_two_iff_integrable_sq h.1.continuous.aestronglyMeasurable).mpr h.2.1

lemma LineMode.transfer (h : LineMode V a f) : Tangential.LineMode V a f :=
  ⟨h.1,h.mem,by rw [h.2.2.1]; exact one_pos,
    by simpa only [A,iteratedDeriv_succ,iteratedDeriv_zero] using h.2.2.2⟩

lemma mode_of_transfer (hf : Tangential.LineMode V a f) (hn : (∫ t, f t ^ 2) = 1) :
    LineMode V a f :=
  ⟨hf.1,(memLp_two_iff_integrable_sq hf.1.continuous.aestronglyMeasurable).mp hf.2.1,
    hn,by simpa only [A,iteratedDeriv_succ,iteratedDeriv_zero] using hf.2.2.2⟩

lemma LineMode.eq_or_neg_of_smul (hf : LineMode V a f) (hg : LineMode V b g)
    (h : ∃ c : ℝ, f = c • g) : f = g ∨ f = -g := by
  obtain ⟨c,rfl⟩ := h
  have he := hf.2.2.1
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,integral_const_mul,hg.2.2.1,mul_one] at he
  rcases sq_eq_one_iff.mp he with rfl | rfl <;> simp

namespace SpectralData

variable (hs : Tangential.LineSpectrum V a f)
include hs

lemma mode : LineMode V a f ∧ ∀ s, 0 < f s := by
  obtain ⟨l,e,_,_,h1,_,he,hpos,hm,_⟩ := hs
  rw [← h1,← he]
  rw [← he] at hpos
  exact ⟨mode_of_transfer (hm 1 le_rfl).1 (hm 1 le_rfl).2,hpos⟩

lemma first : First V a := by
  refine ⟨⟨f,(mode hs).1⟩,?_⟩
  intro c w hw
  obtain ⟨l,e,hl,_,h1,_,_,_,_,hm,_⟩ := hs
  obtain ⟨i,hi,rfl,_⟩ := hm c w hw.transfer
  rw [← h1]
  exact hl.monotoneOn (mem_Ici.mpr le_rfl) hi hi

lemma unit_simple (hg : LineMode V a g) : g = f ∨ g = -f := by
  have hf := (mode hs).1
  obtain ⟨l,e,hl,_,h1,_,he,_,_,hm,_⟩ := hs
  obtain ⟨i,hi,ha,hg'⟩ := hm a g hg.transfer
  have hi' := hl.injOn (show (1 : ℕ) ∈ Ici 1 from mem_Ici.mpr le_rfl) hi (h1.trans ha)
  rw [← hi',he] at hg'
  exact hg.eq_or_neg_of_smul hf hg'

lemma gap : ∃ b > 0, (∃ w, LineMode V b w) ∧
    ∀ c w, LineMode V c w → c ≠ a → b ≤ c := by
  obtain ⟨l,e,hl,_,h1,h2,_,_,hm,hx,_⟩ := hs
  refine ⟨l 2,h2,⟨e 2,mode_of_transfer (hm 2 (by decide)).1 (hm 2 (by decide)).2⟩,?_⟩
  intro c w hw hne
  obtain ⟨i,hi,rfl,_⟩ := hx c w hw.transfer
  have hne' : i ≠ 1 := fun h => hne ((congrArg l h).trans h1)
  exact hl.monotoneOn (show (2 : ℕ) ∈ Ici 1 from by decide) hi (by omega)

end SpectralData

lemma Matched.confines_of_even (h : Matched V) (he : Function.Even V) :
    Tangential.Confines V := by
  obtain ⟨B,_,hB⟩ := h.2.2
  exact ⟨h.1.continuous,he,2*B,fun t => by linarith [(abs_le.mp (hB t)).1,abs_nonneg t]⟩

lemma Matched.regularity (h : Matched V) (he : Function.Even V)
    (hd : ∀ t : ℝ, 0 < t → 0 < deriv V t) :
    ContDiff ℝ ∞ V ∧ Function.Even V ∧ StrictMonoOn V (Ioi 0) ∧
    Tail (fun s => V s - |s|) := by
  refine ⟨h.smooth,he,strictMonoOn_of_deriv_pos (convex_Ioi _) h.1.continuous.continuousOn
    (fun x hx => hd x (interior_subset hx)),Decay.correction_tail h.transfer he⟩

/-- Lemma 2.1. Entire profiles and the two spectral signs. -/
theorem normalProfiles : ∃ v : Normal, ProfileLaws v := by
  obtain ⟨V,U,a,μ,φ,ψ,h⟩ := Tangential.exists_lines
  specialize h 0 0 0 0 0
  change Tangential.MatchedLine V ∧ Tangential.MatchedLine U ∧
    (∀ W, Tangential.MatchedLine W ↔ W = V ∨ W = U) ∧
    ContDiff ℝ ∞ V ∧ ContDiff ℝ ∞ U ∧
    (∀ s, |s| < V s ∧ U s < V s ∧ V (-s) = V s ∧ U (-s) = U s) ∧ U 0 < 0 ∧
    (∀ s, 0 < s → 0 < deriv V s ∧ 0 < deriv U s) ∧
    _ ∧ 0 < a ∧ 0 < μ ∧ Tangential.LineSpectrum U (-a) φ ∧
    Tangential.LineSpectrum V (μ^2) ψ at h
  obtain ⟨hV,hU,hcl,_,_,hval,hneg,hder,_,ha,hμ,hlo,hhi⟩ := h
  have hcu := matched_of_transfer hU
  have hcv := matched_of_transfer hV
  have heU : Function.Even U := fun t => (hval t).2.2.2
  have heV : Function.Even V := fun t => (hval t).2.2.1
  have hz : 0 < V 0 := by simpa using (hval 0).1
  obtain ⟨hm,hp⟩ := SpectralData.mode hlo
  refine ⟨⟨U,V,φ,a⟩,
    ⟨hcu,hcv,hneg,hz,ha,SpectralData.first hlo,hm,hp⟩,?_,fun s => (hval s).2.1,?_,
    Decay.mode_tail (hcu.confines_of_even heU) hU hm.transfer,
    ⟨μ^2,sq_pos_of_pos hμ,SpectralData.first hhi⟩,fun _ => SpectralData.unit_simple hlo,
    SpectralData.gap hlo⟩
  · intro W
    exact ⟨fun hw => ((hcl W).mp hw.transfer).symm,
      fun hw => matched_of_transfer ((hcl W).mpr hw.symm)⟩
  · intro W hw
    rcases (hcl W).mp hw.transfer with rfl|rfl
    · exact hcv.regularity heV (fun t ht => (hder t ht).1)
    · exact hcu.regularity heU (fun t ht => (hder t ht).2)

lemma Matched.even (h : Matched V) : Function.Even V := by
  obtain ⟨v,hv⟩ := normalProfiles
  exact (hv.2.2.2.1 V h).2.1

lemma Matched.confines (h : Matched V) : Tangential.Confines V := h.confines_of_even h.even

lemma LineMode.tail (h : LineMode V a f) (hv : Matched V) : Tail f :=
  Decay.mode_tail hv.confines hv.transfer h.transfer

lemma LineMode.smooth (h : LineMode V a f) (hv : Matched V) : ContDiff ℝ ∞ f :=
  Decay.Generated.mode.smooth (Decay.pair (a := a) hv.transfer h.1 (fun t => (h.transfer.dd t).deriv))

lemma Calibrated.unique {v w : Normal} (hv : Calibrated v) (hw : ProfileLaws w) :
    v = w := by
  -- Identify the matched branches by their signs at zero.
  obtain ⟨hl,hW,hneg,hpos,ha,hmin,hm,hp⟩ := hv
  obtain ⟨⟨hl',hW',hneg',hpos',ha',hmin',hm',hp'⟩,hc,_,_,_,_,hs,_⟩ := hw
  have hu : v.lower = w.lower := ((hc _).mp hl).resolve_right fun he => by
    rw [he] at hneg
    exact (not_lt.mpr hpos'.le) hneg
  have hV : v.upper = w.upper := ((hc _).mp hW).resolve_left fun he => by
    rw [he] at hpos
    exact (not_lt.mpr hpos.le) hneg'
  rw [hu] at hm hmin
  have hnegA := le_antisymm (hmin.2 _ _ hm') (hmin'.2 _ _ hm)
  have heq : v.a = w.a := neg_injective hnegA
  rw [heq] at hm
  have hφ : v.φ = w.φ := (hs _ hm).resolve_right fun he => by
    have hz := hp 0
    rw [he,Pi.neg_apply] at hz
    linarith [hp' 0]
  cases v
  cases w
  simp_all only

lemma Calibrated.laws {v : Normal} (hv : Calibrated v) : ProfileLaws v := by
  obtain ⟨w,hw⟩ := normalProfiles
  rwa [hv.unique hw]

end Corner
