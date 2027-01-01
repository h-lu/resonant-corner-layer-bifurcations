module
public import Resonant.Reduce.Basis

@[expose] public noncomputable section
namespace Corner.Reduce
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti Physical Nonlinear Folds
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N k m : ℕ} {B : Base N} {x y : E N} {f g φ : Field N} {u v w z p q : X B}
    {h a b c μ : ℝ} {U : Family N}

variable {A : Resolution B h f} {I : Set ℝ} {ξ η : E k}



structure Part (A : Resolution B h f) (I : Set ℝ) (k : ℕ) where
  upper : BddAbove I
  size : k = (A.val ⁻¹' I).ncard
  enum : Fin k ≃ (A.val ⁻¹' I)

lemma part (A : Resolution B h f) (I : Set ℝ) (hi : BddAbove I) :
    Nonempty (Part A I (A.val ⁻¹' I).ncard) := by
  let := (A.finite hi).fintype
  exact ⟨hi,rfl,(Fintype.equivFinOfCardEq (Set.fintypeCard_eq_ncard (s := A.val ⁻¹' I))).symm⟩

lemma dotE (ξ η : E k) : ⟪ξ,η⟫ = ∑ i, ξ i*η i := by
  simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,mul_comm]

namespace Part
variable (T : Part A I k)

def ix (i : Fin k) := (T.enum i).val
lemma inj : Function.Injective T.ix := Subtype.val_injective.comp T.enum.injective
lemma mem (i) : A.val (T.ix i) ∈ I := (T.enum i).property
lemma covers {i} (hi : A.val i ∈ I) : ∃ j, T.ix j = i :=
  ⟨T.enum.symm ⟨i,hi⟩,by simp [ix]⟩

def fields (i : Fin k) := A.fields (T.ix i)

include T in
lemma count : Count B.d h f I k := T.size.symm ▸ A.count T.upper

lemma spectral : SpectralFrame B.d h f I T.fields := by
  refine ⟨T.count,fun i => ⟨_,T.mem i,A.mode _⟩,fun i j hij => ?_⟩
  unfold fields
  rw [← pair_rep (A.field_eq _) (A.field_eq _),A.ortho,ite_eq_right (T.inj.ne hij)]

def put : E k →L[ℝ] X B :=
  ∑ i, (EuclideanSpace.proj i : E k →L[ℝ] ℝ).smulRight (A.vec (T.ix i))

def get : X B →L[ℝ] E k :=
  ∑ i, (A.coeff (T.ix i)).smulRight (EuclideanSpace.single i (1:ℝ) : E k)

def image : E k →L[ℝ] X B :=
  ∑ i, (EuclideanSpace.proj i : E k →L[ℝ] ℝ).smulRight
    (A.val (T.ix i) • A.vec (T.ix i))

lemma put_apply (ξ : E k) : T.put ξ = ∑ i, ξ i • A.vec (T.ix i) := by
  simp [put]

lemma image_apply (ξ : E k) :
    T.image ξ = ∑ i, ξ i • (A.val (T.ix i) • A.vec (T.ix i)) := by
  simp [image]

lemma acts (ξ : E k) : Acts h A.base (T.put ξ) (T.image ξ) := by
  rw [put_apply,image_apply]
  exact Acts.sum fun i _ => (A.acts _).smul _

lemma get_apply (u : X B) (i : Fin k) : T.get u i = A.coeff (T.ix i) u := by
  rw [get,sum_apply]
  simp [Pi.single_apply]

lemma coeff_put (ξ : E k) (i : ℕ) :
    A.coeff i (T.put ξ) = ∑ j : Fin k, ξ j * (if i = T.ix j then 1 else 0) := by
  rw [put_apply,map_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [map_smul,smul_eq_mul,Resolution.coeff,A.ortho]

lemma get_put (ξ : E k) : T.get (T.put ξ) = ξ := by
  ext i
  rw [get_apply,coeff_put]
  simp [T.inj.eq_iff]

lemma outside {i : ℕ} (hi : A.val i ∉ I) (ξ : E k) : A.coeff i (T.put ξ) = 0 := by
  rw [coeff_put]
  exact Finset.sum_eq_zero fun j _ => by
    rw [ite_eq_right (show i ≠ T.ix j from fun h => hi (h ▸ T.mem j)),mul_zero]

lemma adjoint (ξ : E k) (u : X B) : pair B (T.put ξ) u = ⟪ξ,T.get u⟫ := by
  rw [put_apply,map_sum,sum_apply,dotE]
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_smul,smul_apply,smul_eq_mul,get_apply]; rfl

end Part


end Corner.Reduce

