module
public import Resonant.Meridian.Inversion

@[expose] public noncomputable section
namespace Corner.Meridian
open Set Filter Topology MeasureTheory
open scoped ContDiff Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {f g w u : Wave} {U V W : WaveJet} {M : Cylinder} {v : Normal}
  {a b c h z x t ε : ℝ} {s : ℂ} {i j k m n : ℕ} {p q : ℝ × ℝ}

variable {y y' w₀ : H}
variable {F G : Line} {d e : ℝ → ℂ} {l r : ℤ}
variable {L : Ladder}
variable {S : Scale} {A : Weight}
variable {u₀ u₁ : graph A} {v₀ v₁ : graph S.A}
variable {P : Problem S}


namespace Resolution

variable (R : Resolution P) {I : Set ℝ}

lemma finite (hI : BddAbove I) : (R.val ⁻¹' I).Finite := by
  obtain ⟨C,hC⟩ := hI
  obtain ⟨n,hn⟩ := eventually_atTop.mp (R.high.eventually (eventually_gt_atTop C))
  exact (finite_Iio n).subset fun i hi => lt_of_not_ge fun h =>
    (hn i h).not_ge (hC (show R.val i ∈ I from hi))

lemma finite_span (hI : BddAbove I) (hv : P.Eigen a v₀) (ha : a ∈ I) :
    J S.A v₀ ∈ Submodule.span ℂ (range fun i : R.val ⁻¹' I => R.basis i) := by
  let F := (R.finite hI).toFinset
  have hz (i : ℕ) (hi : i ∉ F) : R.basis.repr (J S.A v₀) i • R.basis i = 0 := by
    have hne : R.val i ≠ a := fun he => hi ((R.finite hI).mem_toFinset.mpr
      (show R.val i ∈ I from he ▸ ha))
    rw [HilbertBasis.repr_apply_apply,← R.image,(R.eig i).orthogonal hv hne,zero_smul]
  have he := (R.basis.hasSum_repr (J S.A v₀)).unique (hasSum_sum_of_ne_finset_zero hz)
  rw [he]
  refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨⟨i,(R.finite hI).mem_toFinset.mp hi⟩,rfl⟩

lemma upper (hI : BddAbove I) {a : Fin k → ℝ} (w : Fin k → graph S.A)
    (ha : ∀ i, a i ∈ I ∧ P.Eigen (a i) (w i))
    (hn : ∀ i, ‖J S.A (w i)‖ = Real.sqrt period)
    (ho : ∀ i j, i ≠ j → ⟪J S.A (w i),J S.A (w j)⟫_ℂ = 0) :
    k ≤ (R.val ⁻¹' I).ncard := by
  let y (i : Fin k) := (Real.sqrt period:ℂ)⁻¹ • J S.A (w i)
  have hor : Orthonormal ℂ y := by
    refine ⟨fun i => ?_,fun i j hij => ?_⟩
    · simp only [y,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,hn,abs_of_nonneg
        (Real.sqrt_nonneg _),inv_mul_cancel₀ (Real.sqrt_pos.mpr positive).ne']
    · simp only [y,inner_smul_left,inner_smul_right,ho i j hij,mul_zero]
  let := (R.finite hI).fintype
  let E := fun i : R.val ⁻¹' I => R.basis i
  have hli : LinearIndependent ℂ E := R.basis.orthonormal.linearIndependent.comp _ Subtype.val_injective
  have hs : Submodule.span ℂ (range y) ≤ Submodule.span ℂ (range E) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.smul_mem _ _ (R.finite_span hI (ha i).2 (ha i).1)
  have := FiniteDimensional.span_of_finite ℂ (Set.finite_range E)
  have h := Submodule.finrank_mono hs
  rwa [finrank_span_eq_card hor.linearIndependent,finrank_span_eq_card hli,
    Fintype.card_fin,Set.fintypeCard_eq_ncard] at h

end Resolution


end Corner.Meridian
