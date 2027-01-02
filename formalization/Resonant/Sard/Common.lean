module
public import Resonant.Sard.Finite
public import TauCeti.Analysis.Fredholm.LevelSet.Parametric

/-! A single finite-dimensional slice for all solutions in the selected fibre.
The neighbourhoods supplied by the local Sard–Smale theorem are relative to
the zero set. We lift them to open sets before using compactness. -/
public noncomputable section
namespace Corner.Slice
open Set Filter Function Topology
open scoped ContDiff
set_option autoImplicit false
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [AddCommGroup Z] [Module ℝ Z]
  [MetricSpace Z] [IsUniformAddGroup Z] [ContinuousSMul ℝ Z]
  {U : Set X} {V : Set Z} {f : X × Z → Y} {K : Z → Set X} {a : Z} {x : X}
variable [CompleteSpace X] [CompleteSpace Y]
variable {k : ℕ} {L : E k →L[ℝ] Z}

omit [CompleteSpace X] [CompleteSpace Y] [IsUniformAddGroup Z] [ContinuousSMul ℝ Z] in
lemma at_origin (hs : Slices U V f) (ha : a ∈ V) (hx : x ∈ U) (L : E k →L[ℝ] Z) :
    ContDiffAt ℝ ∞ (restrictFamily f a L) (x,0) :=
  hs.2.2 k L a x hx 0 (by simpa using ha)

lemma covers_near (ho : IsOpen U) (hs : Slices U V f) (ha : a ∈ V) (hx : x ∈ U)
    {s : Set Z} (hst : s.Finite) (hc : covers f x a s) :
    x ∈ interior {y | covers f y a s} := by
  obtain ⟨k,L,he⟩ := parametrize s hst
  have ht := at_origin hs ha hx L
  have hsurj := (covers_iff he (ht.differentiableAt (by simp))).mp hc
  have hv := (ht.continuousAt_fderiv (by simp)).tendsto.eventually
    (surjective_open.eventually_mem hsurj)
  have hm : Tendsto (fun y : X => (y,(0 : E k))) (𝓝 x) (𝓝 (x,0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [ho.eventually_mem hx, hm.eventually hv] with y hy hyt
  exact (covers_iff he ((at_origin hs ha hy L).differentiableAt (by simp))).mpr hyt

lemma common (ho : IsOpen U) (hs : Slices U V f) (hk : Selected U V f K) (ha : a ∈ V)
    (ht : ∀ x ∈ K a, AugmentedOnto f x a) :
    ∃ (k : ℕ) (L : E k →L[ℝ] Z), ∀ x ∈ K a,
      Surjective (fderiv ℝ (restrictFamily f a L) (x,0)) := by
  let I := {s : Set Z // s.Finite}
  let O := fun s : I => interior {y | covers f y a s.val}
  have hc : K a ⊆ ⋃ s, O s := by
    intro x hx
    obtain ⟨s,hf,hc⟩ := exists_covers (ht _ hx)
    exact mem_iUnion.mpr ⟨⟨s,hf⟩,covers_near ho hs ha (hk.1 a ha x hx).1 hf hc⟩
  obtain ⟨t,ht'⟩ := (compact hk ha).elim_finite_subcover O (fun _ => isOpen_interior) hc
  let s := ⋃ i ∈ t, (i : I).val
  have hf : s.Finite := t.finite_toSet.biUnion (fun i _ => i.property)
  obtain ⟨k,L,hL⟩ := parametrize s hf
  refine ⟨k,L,fun x hx => ?_⟩
  obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp (ht' hx)
  apply (covers_iff hL ((at_origin hs ha (hk.1 a ha x hx).1 L).differentiableAt (by simp))).mp
  exact covers_mono (s := i.val) (interior_subset hxi)
    (fun z hz => mem_iUnion₂.mpr ⟨i,hi,hz⟩)

omit [IsUniformAddGroup Z] [ContinuousSMul ℝ Z] in
lemma exceptional (hs : Slices U V f) (hk : Selected U V f K) (ha : a ∈ V)
    (hx : x ∈ K a) (ht : AugmentedOnto f x a)
    (hL : Surjective (fderiv ℝ (restrictFamily f a L) (x,0))) :
    ∃ O : Set (X × E k), IsOpen O ∧ (x,0) ∈ O ∧
    ∃ B : Set (E k), IsNowhereDense B ∧
      ∀ z ∈ O, a + L z.2 ∈ V → z.1 ∈ K (a+L z.2) →
        ¬ Surjective (PartialX f (z.1,a+L z.2)) → z.2 ∈ B := by
  let G := restrictFamily f a L
  have h := at_origin hs ha (hk.1 a ha x hx).1 L
  let S := {z | G z = 0}
  let z : S := ⟨(x,0),by simpa [S,G,restrictFamily] using (hk.1 a ha x hx).2⟩
  have hf : ((fderiv ℝ G (x,0)).comp (ContinuousLinearMap.inl ℝ X (E k))).IsFredholm := by
    rw [partial_left (h.differentiableAt (by simp))]
    simpa using ht.1
  obtain ⟨Q,hQ,B,hB,hbad⟩ :=
    TauCeti.exists_mem_nhds_isNowhereDense_not_surjective_fderiv_comp_inl
      (f := G) (c := 0) z h hf hL (by simp)
  rw [nhds_subtype,mem_comap] at hQ
  obtain ⟨P,hP,hsub⟩ := hQ
  obtain ⟨O,hO,ho,hz⟩ := mem_nhds_iff.mp hP
  refine ⟨O,ho,hz,B,hB,?_⟩
  rintro ⟨u,b⟩ hu hb hK hn
  have hi := hk.1 _ hb u hK
  let w : S := ⟨(u,b),hi.2⟩
  have hw : w ∈ Q := hsub (show (u,b) ∈ P from hO hu)
  apply hbad w hw
  have hd : DifferentiableAt ℝ G (u,b) := (hs.2.2 k L a u hi.1 b hb).differentiableAt (by simp)
  exact fun h' => hn ((partial_left hd) ▸ h')

end Corner.Slice
