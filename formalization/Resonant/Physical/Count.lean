module
public import Resonant.Physical.Expansion

/-! Counting all classical physical eigenvectors, with multiplicity.
The upper bound requires only the forward direction of Green's identity. -/
public noncomputable section
namespace Corner.Physical.Expansion
open MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace
set_option autoImplicit false
variable {N : ℕ} {d : Data N} {b : Field N} {U : Family N} {h l : ℝ} {c : Line}
  {s : Setup d U h b c} (A : Expansion s) {S : Set ℝ} {v : Space s.geom}
  {e : ℕ → Field N}

lemma finite_span (hS : BddAbove S) (hv : s.Eigen l v) (hl : l ∈ S) :
    s.K v ∈ Submodule.span ℝ (range fun i : A.val ⁻¹' S => A.basis i) := by
  let F := (A.finite hS).toFinset
  have hz (i : ℕ) (hi : i ∉ F) : A.basis.repr (s.K v) i • A.basis i = 0 := by
    have hne : A.val i ≠ l := fun he => hi ((A.finite hS).mem_toFinset.mpr
      (show A.val i ∈ S from he ▸ hl))
    rw [HilbertBasis.repr_apply_apply,← A.image,(A.eig i).orthogonal hv hne,zero_smul]
  have he := (A.basis.hasSum_repr (s.K v)).unique (hasSum_sum_of_ne_finset_zero hz)
  rw [he]
  refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨⟨i,(A.finite hS).mem_toFinset.mp hi⟩,rfl⟩

lemma upper (hS : BddAbove S) {k : ℕ} (a : Fin k → ℝ) (w : Fin k → Field N)
    (ha : ∀ i, a i ∈ S ∧ WMode d U b c h (a i) (w i))
    (ho : ∀ i j, i ≠ j → weighted d b c h (w i) (w j) = 0) :
    k ≤ (A.val ⁻¹' S).ncard := by
  classical
  have hw i := forward s.geom s.pos s.sm s.bp (ha i).2
  choose v hv using fun i => represent s.geom (hw i).1
  have he i := (s.weak_iff (hv i)).mp (hw i)
  have hor : Orthonormal ℝ (fun i => s.K (v i)) := by
    refine ⟨fun i => ?_,fun i j hij => ?_⟩
    · have hh := (he i).1
      rw [real_inner_self_eq_norm_sq] at hh
      nlinarith [norm_nonneg (s.K (v i))]
    · change ⟪s.K (v i),s.K (v j)⟫ = 0
      rw [s.K_mass (hv i) (hv j)]
      exact ho i j hij
  let := (A.finite hS).fintype
  let E := fun i : A.val ⁻¹' S => A.basis i
  have hli : LinearIndependent ℝ E := A.basis.orthonormal.linearIndependent.comp _
    Subtype.val_injective
  have hs : Submodule.span ℝ (range fun i => s.K (v i)) ≤ Submodule.span ℝ (range E) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact A.finite_span hS (he i).2 (ha i).1
  have := FiniteDimensional.span_of_finite ℝ (Set.finite_range E)
  have h := Submodule.finrank_mono hs
  rwa [finrank_span_eq_card hor.linearIndependent,finrank_span_eq_card hli,
    Fintype.card_fin,Set.fintypeCard_eq_ncard] at h

lemma count (hS : BddAbove S) (he : ∀ i, WMode d U b c h (A.val i) (e i))
    (ho : ∀ i j, i ≠ j → weighted d b c h (e i) (e j) = 0) :
    WCount d U b c h S (A.val ⁻¹' S).ncard := by
  classical
  let := (A.finite hS).fintype
  let p := (Fintype.equivFinOfCardEq (Set.fintypeCard_eq_ncard (s := A.val ⁻¹' S))).symm
  constructor
  · refine ⟨fun i => A.val (p i),fun i => e (p i),fun i => ⟨(p i).2,he _⟩,?_⟩
    exact fun i j hij => ho _ _ (fun h => hij (p.injective (Subtype.ext h)))
  · rintro k ⟨a,w,ha,hw⟩
    exact A.upper hS a w ha hw

end Corner.Physical.Expansion
