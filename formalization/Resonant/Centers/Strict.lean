module
public import Resonant.Crossing.Passage
public import Corner.Waves

@[expose] public noncomputable section
namespace Corner.Centers
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Crossing
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {F : Bool → Line} {f g : Line} {a b x y h c r s u t C A B ε δ ρ η : ℝ} {n m j i : ℕ}


lemma strict (hf : Rising f c ε) (hc : 0 < c) (ha : a ∈ Ioo 0 ε)
    (hb : b ∈ Ioo 0 ε) (hab : a < b)
    (hl : |f a| < c) (hr : |f b| < c) : f a < f b := by
  let w := max |f a| |f b|
  have hw : w < c := max_lt hl hr
  have ht : Icc a b ⊆ Ioo 0 ε := Icc_subset_Ioo ha.1 hb.2
  have hd : ∀ᵐ t ∂volume.restrict (Icc a b), c/b ≤ deriv f t := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset ht hf.2,
      ae_restrict_mem measurableSet_Icc] with t h hh
    have hs := h ((hf.between hc hw ha hb hh (le_max_left ..) (le_max_right ..)).trans hw.le)
    exact (div_le_div_of_nonneg_left hc.le (ht hh).1 hh.2).trans
      ((div_le_iff₀' (ht hh).1).mpr hs)
  have hh := ac_bound (ac_sub hf.1 ha hb hab.le) hab.le hd
  exact sub_pos.mp ((mul_pos (sub_pos.mpr hab) (div_pos hc hb.1)).trans_le hh)

lemma earlier (hf : Rising f c ε) (hc : 0 < c) (ha : a ∈ Ioo 0 ε)
    (ht : t ∈ Ioo 0 ε) (ht' : t ≤ a) (hl : |f a| < c) (hs : f a < 0) :
    f t < 0 := by
  have hh := hf.increasing hc ht ha ht'
  simp only [Function.comp_apply,clamp_eq hl.le] at hh
  unfold clamp Outside.clip at hh
  exact lt_of_le_of_lt ((le_max_left ..).trans
    ((min_le_iff.mp hh).resolve_right (by linarith))) hs

lemma later (hf : Rising f c ε) (hc : 0 < c) (hb : b ∈ Ioo 0 ε)
    (ht : t ∈ Ioo 0 ε) (ht' : b ≤ t) (hr : |f b| < c) (hs : 0 < f b) :
    0 < f t := by
  have hh := hf.increasing hc hb ht ht'
  simp only [Function.comp_apply,clamp_eq hr.le] at hh
  unfold clamp Outside.clip at hh
  exact hs.trans_le ((le_max_iff.mp (hh.trans (min_le_left ..))).resolve_right (by linarith))

/-- Every copy and its arithmetic mean are strictly increasing in the
same small interval. Their signs outside that interval prevent extra roots. -/
structure Passage (f : Line) (a b ε : ℝ) : Prop where
  left : a ∈ Ioo 0 ε
  right : b ∈ Ioo 0 ε
  ordered : a < b
  continuous : ContinuousOn f (Icc a b)
  strict : StrictMonoOn f (Icc a b)
  neg : ∀ t ∈ Ioo 0 ε, t ≤ a → f t < 0
  pos : ∀ t ∈ Ioo 0 ε, b ≤ t → 0 < f t

lemma passes (hf : Rising f c ε) (hc : 0 < c) (ha : a ∈ Ioo 0 ε)
    (hb : b ∈ Ioo 0 ε) (hab : a < b)
    (hl : |f a| < c) (hr : |f b| < c) (hneg : f a < 0) (hpos : 0 < f b) :
    Passage f a b ε := by
  have ht : Icc a b ⊆ Ioo 0 ε := Icc_subset_Ioo ha.1 hb.2
  refine ⟨ha,hb,hab,hf.1.continuousOn.mono ht,?_,fun _ h hu =>
    earlier hf hc ha h hu hl hneg,fun _ h hu => later hf hc hb h hu hr hpos⟩
  have hh (t) (h : t ∈ Icc a b) : |f t| < c :=
    (hf.between hc (max_lt hl hr) ha hb h (le_max_left ..) (le_max_right ..)).trans_lt
      (max_lt hl hr)
  exact fun x hx y hy hxy => strict hf hc (ht hx) (ht hy) hxy (hh _ hx) (hh _ hy)


end Corner.Centers
