module
public import Resonant.Sard.Selection

/-! Selecting finitely many directions from the algebraic cokernel and
computing the full derivative on an affine slice. -/
@[expose] public noncomputable section
namespace Corner.Slice
open Set Filter Function Topology
open scoped ContDiff
set_option autoImplicit false
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [AddCommGroup Z] [Module ℝ Z]
  [MetricSpace Z] [IsUniformAddGroup Z] [ContinuousSMul ℝ Z]
  {U : Set X} {V : Set Z} {f : X × Z → Y} {K : Z → Set X} {a : Z} {x : X}

lemma finite_directions {ι : Type} (S : Submodule ℝ Y) (hS : S.CoFG)
    (d : ι → Y) (h : S ⊔ Submodule.span ℝ (range d) = ⊤) :
    ∃ D : Set ι, D.Finite ∧ S ⊔ Submodule.span ℝ (d '' D) = ⊤ := by
  have hs : Submodule.span ℝ (S.mkQ '' range d) = ⊤ := by
    rw [← Submodule.map_span, S.map_mkQ_eq_top]
    exact h
  have hfg : (Submodule.span ℝ (S.mkQ '' range d)).FG := by
    rw [hs]
    exact Module.finite_def.mp hS
  obtain ⟨T,hT,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp hfg
  have ht : ∀ y : T, ∃ i, S.mkQ (d i) = y.val := by
    intro y
    obtain ⟨_,⟨i,rfl⟩,hi⟩ := hT y.property
    exact ⟨i,hi⟩
  choose i hi using ht
  refine ⟨range i,finite_range i,?_⟩
  rw [← S.map_mkQ_eq_top,Submodule.map_span]
  refine top_unique ?_
  rw [← hs,he]
  apply Submodule.span_mono
  intro y hy
  exact ⟨d (i ⟨y,hy⟩),mem_image_of_mem _ (mem_range_self _), hi ⟨y,hy⟩⟩

lemma parametrize (s : Set Z) (hs : s.Finite) :
    ∃ (k : ℕ) (L : E k →L[ℝ] Z), range L = (Submodule.span ℝ s : Set Z) := by
  let M := Submodule.span ℝ s
  let : FiniteDimensional ℝ M := (Submodule.fg_iff_finiteDimensional _).mp (Submodule.fg_span hs)
  let k := Module.finrank ℝ M
  let e := LinearEquiv.ofFinrankEq (E k) M (R := ℝ) finrank_euclideanSpace_fin
  let L := (M.subtype.comp e.toLinearMap).toContinuousLinearMap
  refine ⟨k,L,Set.ext fun z => ⟨?_,?_⟩⟩
  · rintro ⟨b,rfl⟩
    exact (e b).property
  · intro hz
    obtain ⟨b,hb⟩ := e.surjective ⟨z,hz⟩
    exact ⟨b,congrArg Subtype.val hb⟩

def direction (f : X × Z → Y) (x : X) (a v : Z) : Y :=
  deriv (fun t : ℝ => f (x,a+t • v)) 0

def covers (f : X × Z → Y) (x : X) (a : Z) (s : Set Z) : Prop :=
  (PartialX f (x,a)).range ⊔
    Submodule.span ℝ (direction f x a '' (Submodule.span ℝ s : Set Z)) = ⊤

omit [MetricSpace Z] [IsUniformAddGroup Z] [ContinuousSMul ℝ Z] in
lemma covers_mono {s s' : Set Z} (h : covers f x a s) (hi : s ⊆ s') : covers f x a s' := by
  unfold covers at *
  exact top_unique (h.ge.trans (sup_le_sup_left
    (Submodule.span_mono (image_mono (Submodule.span_mono hi))) _))

omit [MetricSpace Z] [IsUniformAddGroup Z] [ContinuousSMul ℝ Z] in
lemma exists_covers (h : AugmentedOnto f x a) : ∃ s : Set Z, s.Finite ∧ covers f x a s := by
  obtain ⟨s,hs,hc⟩ := finite_directions _ h.1.finite_coker (direction f x a) h.2
  exact ⟨s,hs,top_unique (hc.ge.trans (sup_le_sup_left
    (Submodule.span_mono (image_mono Submodule.subset_span)) _))⟩

variable {k : ℕ} {L : E k →L[ℝ] Z}

def restrictFamily (f : X × Z → Y) (a : Z) (L : E k →L[ℝ] Z) (z : X × E k) : Y :=
  f (z.1,a+L z.2)

omit [IsUniformAddGroup Z] [ContinuousSMul ℝ Z] in
lemma partial_left {b : E k} (h : DifferentiableAt ℝ (restrictFamily f a L) (x,b)) :
    (fderiv ℝ (restrictFamily f a L) (x,b)).comp (ContinuousLinearMap.inl ℝ X (E k)) =
      PartialX f (x,a+L b) := by
  have he : HasFDerivAt (fun p : X => (p,b)) (ContinuousLinearMap.inl ℝ X (E k)) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const b x)
  exact (h.hasFDerivAt.comp x he).fderiv.symm

omit [IsUniformAddGroup Z] [ContinuousSMul ℝ Z] in
lemma along (h : DifferentiableAt ℝ (restrictFamily f a L) (x,0)) (v : E k) :
    direction f x a (L v) = (fderiv ℝ (restrictFamily f a L) (x,0)) (0,v) := by
  have hh : HasDerivAt (fun t : ℝ => (x,t • v)) (0,v) 0 := by
    simpa only [one_smul] using
      (hasDerivAt_const (0 : ℝ) x).prodMk ((hasDerivAt_id' (0 : ℝ)).smul_const v)
  have ht : HasFDerivAt (restrictFamily f a L)
      (fderiv ℝ (restrictFamily f a L) (x,0)) (x,(0 : ℝ) • v) := by
    rw [zero_smul]
    exact h.hasFDerivAt
  simpa only [direction,comp_def,restrictFamily,map_smul] using (ht.comp_hasDerivAt 0 hh).deriv

omit [IsUniformAddGroup Z] [ContinuousSMul ℝ Z] in
lemma covers_iff {s : Set Z} (he : range L = (Submodule.span ℝ s : Set Z))
    (h : DifferentiableAt ℝ (restrictFamily f a L) (x,0)) :
    covers f x a s ↔ Surjective (fderiv ℝ (restrictFamily f a L) (x,0)) := by
  let T := fderiv ℝ (restrictFamily f a L) (x,0)
  let A := T.comp (ContinuousLinearMap.inl ℝ X (E k))
  let B := T.comp (ContinuousLinearMap.inr ℝ X (E k))
  have hA : A = PartialX f (x,a) := by simpa using partial_left h
  have hB : direction f x a '' (Submodule.span ℝ s : Set Z) = (B.range : Set Y) := by
    rw [← he]
    ext y
    constructor
    · rintro ⟨_,⟨v,rfl⟩,rfl⟩
      exact ⟨v,(along h v).symm⟩
    · rintro ⟨v,rfl⟩
      exact ⟨L v, ⟨v,rfl⟩,along h v⟩
  change _ ↔ Surjective T
  rw [covers,← hA,hB,Submodule.span_eq,← ContinuousLinearMap.range_coprod,
    show A.coprod B = T from T.coprod_comp_inl_inr]
  exact LinearMap.range_eq_top

end Corner.Slice
