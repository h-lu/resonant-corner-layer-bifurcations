module
public import Resonant.Meridian.Order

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
namespace Realization
variable (D : Realization v M h m) {r t₀ : graph D.scale.A}
variable (R : Resolution D.prob) {I : Set ℝ} {e₀ : ℕ → Wave}


lemma classical_upper (hI : BddAbove I) (a : Fin k → ℝ) (e : Fin k → Wave)
    (ha : ∀ i, a i ∈ I ∧ CMode v M h m (a i) (e i))
    (ho : ∀ i j, i ≠ j → bracket (e i) (e j) = 0) :
    k ≤ (R.val ⁻¹' I).ncard := by
  have ht i := (ha i).2.1
  have he i := (D.classical (ht i)).mp (ha i).2
  refine R.upper (a := a) hI (fun i => lift D.scale (ht i)) (fun i => ⟨(ha i).1,(he i).2⟩)
    (fun i => (read (mem (ht i))).normal_iff.mp (he i).1) ?_
  intro i j hij
  rw [J_lift,J_lift,(read (mem (ht i))).scalar (read (mem (ht j))),ho i j hij,mul_zero]

lemma count (hI : BddAbove I) (he : ∀ i, CMode v M h m (R.val i) (e₀ i))
    (ho : ∀ i j, i ≠ j → bracket (e₀ i) (e₀ j) = 0) :
    CCount v M h m I (R.val ⁻¹' I).ncard := by
  let := (R.finite hI).fintype
  let p := (Fintype.equivFinOfCardEq (Set.fintypeCard_eq_ncard (s := R.val ⁻¹' I))).symm
  constructor
  · refine ⟨fun i => R.val (p i),fun i => e₀ (p i),fun i => ⟨(p i).2,he _⟩,?_⟩
    exact fun i j hij => ho _ _ (fun he => hij (p.injective (Subtype.ext he)))
  · rintro k ⟨a,w,ha,hw⟩
    exact D.classical_upper R hI a w ha hw

lemma ordered (he : ∀ i, CMode v M h m (R.val i) (e₀ i))
    (ho : ∀ i j, i ≠ j → bracket (e₀ i) (e₀ j) = 0) (i : ℕ) :
    COrdered v M h m (i+1) (R.val i) := by
  refine ⟨⟨e₀ i,he i⟩,_,_,D.count R bddAbove_Iio he ho,D.count R bddAbove_Iic he ho,?_,?_⟩
  · have hs : R.val ⁻¹' Iio (R.val i) ⊆ Iio i := fun j hj =>
      lt_of_not_ge (fun h => (not_lt.mpr (R.mono h)) hj)
    simpa using Nat.lt_succ_of_le (Set.ncard_le_ncard hs (finite_Iio i))
  · have hs : Iic i ⊆ R.val ⁻¹' Iic (R.val i) := fun _ hj => R.mono hj
    simpa using Set.ncard_le_ncard hs (R.finite bddAbove_Iic)

end Realization


end Corner.Meridian
