module
public import Corner.Tools
public import TauCeti.Analysis.Normed.Operator.Surjective

/-! Compactness of the selected fibre and openness on the whole selection. -/
public noncomputable section
namespace Corner.Slice
open Set Filter Function Topology
open scoped ContDiff
set_option autoImplicit false
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [AddCommGroup Z] [Module ℝ Z]
  [MetricSpace Z] [IsUniformAddGroup Z] [ContinuousSMul ℝ Z]
  {U : Set X} {V : Set Z} {f : X × Z → Y} {K : Z → Set X} {a : Z} {x : X}

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] [AddCommGroup Z] [Module ℝ Z]
  [IsUniformAddGroup Z] [ContinuousSMul ℝ Z] in
lemma compact (hk : Selected U V f K) (ha : a ∈ V) : IsCompact (K a) := by
  apply isCompact_iff_isSeqCompact.mpr
  intro u hu
  obtain ⟨s,hs,x,hx,ht⟩ := hk.2 a ha (fun _ => a) (fun _ => ha) tendsto_const_nhds u hu
  exact ⟨x,hx,s,hs,ht⟩

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] [AddCommGroup Z] [Module ℝ Z]
  [IsUniformAddGroup Z] [ContinuousSMul ℝ Z] in
lemma near {P : Type} [MetricSpace P] {p : P} {g : P → Z}
    (hk : Selected U V f K) (hp : IsOpen V) (ha : a ∈ V)
    (hg : Tendsto g (𝓝 p) (𝓝 a)) {R : X × P → Prop}
    (hl : ∀ x ∈ K a, ∀ᶠ z in 𝓝 (x,p), R z) :
    ∀ᶠ b in 𝓝 p, ∀ x ∈ K (g b), R (x,b) := by
  by_contra hn
  have hb : ∃ᶠ b in 𝓝 p, (∃ x ∈ K (g b), ¬ R (x,b)) ∧ g b ∈ V := by
    have h := (not_eventually.mp hn).and_eventually (hg.eventually (hp.eventually_mem ha))
    simpa using h
  obtain ⟨b,ht,hb⟩ := frequently_iff_seq_forall.mp hb
  choose u hu hbad using fun i => (hb i).1
  obtain ⟨s,hs,x,hx,hu'⟩ := hk.2 a ha (g ∘ b) (fun i => (hb i).2) (hg.comp ht) u hu
  obtain ⟨i,hi⟩ := ((hu'.prodMk_nhds (ht.comp hs.tendsto_atTop)).eventually (hl x hx)).exists
  exact hbad (s i) hi

lemma surjective_open [CompleteSpace X] [CompleteSpace Y] :
    IsOpen {T : X →L[ℝ] Y | Surjective T} := by
  rw [Metric.isOpen_iff]
  intro T ht
  obtain ⟨R,hR⟩ := T.exists_nonlinearRightInverse_of_surjective (LinearMap.range_eq_top.mpr ht)
  have hn : 0 < (R.nnNorm : ℝ) := hR
  refine ⟨(R.nnNorm : ℝ)⁻¹,inv_pos.mpr hn,fun S hS => ?_⟩
  exact T.surjective_of_norm_sub_lt_inv_rightInverse S R (by rwa [Metric.mem_ball,dist_eq_norm] at hS)

omit [IsUniformAddGroup Z] [ContinuousSMul ℝ Z] in
lemma regular_open [CompleteSpace X] [CompleteSpace Y]
    (ho : IsOpen U) (hp : IsOpen V) (hs : Slices U V f) (hk : Selected U V f K) :
    IsOpen (RegularParameters V f K) := by
  rw [isOpen_iff_mem_nhds]
  rintro a ⟨ha,hr⟩
  have hm : ∀ᶠ b in 𝓝 a, ∀ x ∈ K b, Surjective (PartialX f (x,b)) := by
    refine near (R := fun z => Surjective (PartialX f z)) (g := id) hk hp ha tendsto_id ?_
    intro x hx
    have hi : (x,a) ∈ U ×ˢ V := ⟨(hk.1 a ha x hx).1,ha⟩
    have hc := (hs.2.1 (x,a) hi).continuousAt ((ho.prod hp).mem_nhds hi)
    exact hc.tendsto.eventually (surjective_open.eventually_mem (hr x hx))
  exact (hp.eventually_mem ha).and hm

end Corner.Slice
