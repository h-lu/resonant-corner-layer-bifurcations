module
public import Resonant.SurfaceSpec.Modes

@[expose] public noncomputable section
namespace Corner.SurfaceSpec
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 470000
open Physical Outside
open SliceForm (tang tang_inner symmetry perp)
open Virial (divergence)
open Compression (window short)
variable {N n : ℕ} {d : Data N} {x y z e w : E N} {D : Set (E N)} {T : Collar d}
  {f g u p q V : Field N} {X Y : E N → E N} {χ η : Line} {v : Normal} {W : Coeff N}
  {r t a b c h C ε δ : ℝ} {i j m : ℕ}
open Surface (C2 Sheet grad energy form op)
variable {B : Sheet N} {ρ : Field N} {ξ ζ : B.space} {l ℓ : ℝ}

namespace Expansion
variable {s : DataSet B a V 1} (A : Expansion s) {S : Set ℝ}

lemma upper (hm : Matches s v W h) (hS : BddAbove S) {k : ℕ} (l : Fin k → ℝ) (w : Fin k → Field N)
    (ha : ∀ i, l i ∈ S ∧ SurfaceMode v B.d B.D W h (l i) (w i))
    (ho : ∀ i j, i ≠ j → surfacePair B.D (w i) (w j) = 0) :
    k ≤ (A.val ⁻¹' S).ncard := by
  choose z hv using fun i => B.read (Surface.c2 (ha i).2.1)
  have he i := (DataSet.mode hm (hv i)).mp (ha i).2
  have hor : Orthonormal ℝ (fun i => s.K (z i)) := by
    refine ⟨fun i => ?_,fun i j hij => ?_⟩
    · have hh := (he i).2.1
      rw [real_inner_self_eq_norm_sq] at hh
      nlinarith [norm_nonneg (s.K (z i))]
    · change ⟪s.K (z i),s.K (z j)⟫ = 0
      rw [s.classical_pair (hv i) (hv j)]
      exact ho i j hij
  let := (A.finite hS).fintype
  let E := fun i : A.val ⁻¹' S => A.basis i
  have hli : LinearIndependent ℝ E := A.basis.orthonormal.linearIndependent.comp _
    Subtype.val_injective
  have hs : Submodule.span ℝ (range fun i => s.K (z i)) ≤ Submodule.span ℝ (range E) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact A.finite_span hS (he i).2.2 (ha i).1
  have := FiniteDimensional.span_of_finite ℝ (Set.finite_range E)
  have h := Submodule.finrank_mono hs
  rwa [finrank_span_eq_card hor.linearIndependent,finrank_span_eq_card hli,
    Fintype.card_fin,Set.fintypeCard_eq_ncard] at h

lemma count (hm : Matches s v W h) (hS : BddAbove S) :
    SurfaceCount v B.d B.D W h S (A.val ⁻¹' S).ncard := by
  obtain ⟨e,he,ho⟩ := A.modes hm
  classical
  let := (A.finite hS).fintype
  let p := (Fintype.equivFinOfCardEq (Set.fintypeCard_eq_ncard (s := A.val ⁻¹' S))).symm
  constructor
  · refine ⟨fun i => A.val (p i),fun i => e (p i),fun i => ⟨(p i).2,(he _).2⟩,?_⟩
    exact fun i j hij => ho _ _ (fun h => hij (p.injective (Subtype.ext h)))
  · rintro k ⟨a,w,ha,hw⟩
    exact A.upper hm hS a w ha hw


lemma ordered (hm : Matches s v W h) (i : ℕ) :
    SurfaceOrdered v B.d B.D W h (i+1) (A.val i) := by
  obtain ⟨e,he,_⟩ := A.modes hm
  refine ⟨⟨e i,(he i).2⟩,_,_,A.count hm bddAbove_Iio,A.count hm bddAbove_Iic,?_,?_⟩
  · have hs : A.val ⁻¹' Iio (A.val i) ⊆ Iio i := fun j hj =>
      lt_of_not_ge (fun h => (not_lt.mpr (A.mono h)) hj)
    simpa using Nat.lt_succ_of_le (Set.ncard_le_ncard hs (finite_Iio i))
  · have hs : Iic i ⊆ A.val ⁻¹' Iic (A.val i) := fun _ hj => A.mono hj
    simpa using Set.ncard_le_ncard hs (A.finite bddAbove_Iic)


end Expansion

end Corner.SurfaceSpec
