module
public import Resonant.PhaseIndex.Split

@[expose] public noncomputable section
namespace Corner.PhaseIndex
open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
open MovingJet RadialJet BlockSpeed
variable {k n m j l : ℕ} {x y u w : E k} {Φ Ψ : E k → ℝ} {F G Q : E k → E k}
    {a b c d s t r A B C H ε δ η ρ p : ℝ} {J K : E k →L[ℝ] E k} {tor : Bool}
open Module Reduce
variable {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  {L : E m →L[ℝ] E m} {M : E n →L[ℝ] E n} {q i : ℕ}
variable {D : (E m × E n) ≃ₗ[ℝ] E k}

lemma Split.kernel (h : Split D J L M) (z : E m × E n) :
    J (D z) = 0 ↔ L z.1 = 0 ∧ M z.2 = 0 := by
  constructor
  · intro hz
    constructor
    · apply ext_inner_right ℝ
      intro u
      simpa [hz] using (h z (u,0)).symm
    · apply ext_inner_right ℝ
      intro u
      simpa [hz] using (h z (0,u)).symm
  · rintro ⟨hl,hm⟩
    apply ext_inner_right ℝ
    intro w
    obtain ⟨y,rfl⟩ := D.surjective w
    simp [h z y,hl,hm]

abbrev Ker (J : E k →L[ℝ] E k) := ↥(LinearMap.ker J.toLinearMap)

lemma Split.nullity_add (h : Split D J L M) : nullity J = nullity L + nullity M := by
  let R : (Ker L × Ker M) →ₗ[ℝ] E k :=
    D.toLinearMap.comp ((LinearMap.ker L.toLinearMap).subtype.prodMap
      (LinearMap.ker M.toLinearMap).subtype)
  let U : (Ker L × Ker M) →ₗ[ℝ] Ker J :=
    R.codRestrict _ (fun z => (h.kernel _).mpr ⟨z.1.2,z.2.2⟩)
  have hu : Function.Bijective U := by
    constructor
    · intro x y he
      have hx : D (x.1,x.2) = D (y.1,y.2) := congrArg Subtype.val he
      have hr := D.injective hx
      exact Prod.ext (Subtype.ext (congrArg Prod.fst hr)) (Subtype.ext (congrArg Prod.snd hr))
    · intro x
      have he : J (D (D.symm x)) = 0 := by rw [D.apply_symm_apply]; exact x.2
      obtain ⟨h₁,h₂⟩ := (h.kernel _).mp he
      exact ⟨(⟨_,h₁⟩,⟨_,h₂⟩),Subtype.ext (D.apply_symm_apply _)⟩
  exact (LinearEquiv.ofBijective U hu).finrank_eq.symm.trans finrank_prod

theorem Split.inertia_add (h : Split D J L M) (hj : Sym J)
    (hl : FiniteInertia L q i) (hm : FiniteInertia M j l) :
    FiniteInertia J (q+j) (i+l) := by
  obtain ⟨hs,rfl,rfl⟩ := get hl
  obtain ⟨ht,rfl,rfl⟩ := get hm
  exact ⟨hj,Negative.dim k,h.index_add hj hs ht,h.nullity_add⟩

end Corner.PhaseIndex
