module
public import Resonant.Cluster.Frame
@[expose] public noncomputable section
namespace Corner.Cluster
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Nonlinear Folds Reduce
variable {N k n m : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u v w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k}
variable {β : Weight B}
variable {A : Spectrum β U h} {T : Frame B k} {D : MatrixR k}

structure Band (A : Spectrum β U h) (I : Set ℝ) (k : ℕ) where
  upper : BddAbove I
  enum : Fin k ≃ (A.val ⁻¹' I)

lemma band (A : Spectrum β U h) (hI : BddAbove I) :
    Nonempty (Band A I (A.val ⁻¹' I).ncard) := by
  let := (A.finite hI).fintype
  exact ⟨hI,(Fintype.equivFinOfCardEq (Set.fintypeCard_eq_ncard (s := A.val ⁻¹' I))).symm⟩

lemma band_of_count (A : Spectrum β U h) (hI : BddAbove I)
    (hc : 0 < c h) (he : WCount B.d U β.field c h I k) : Nonempty (Band A I k) :=
  (he.unique (A.count hI hc)).symm ▸ band A hI

namespace Band
variable (M : Band A I k)

def ix (j : Fin k) := (M.enum j).val
lemma injective : Function.Injective M.ix := Subtype.val_injective.comp M.enum.injective
lemma mem (j : Fin k) : A.val (M.ix j) ∈ I := (M.enum j).property
lemma covers {i} (hi : A.val i ∈ I) : ∃ j, M.ix j = i :=
  ⟨M.enum.symm ⟨i,hi⟩,by simp [ix]⟩

include M in
lemma count (hc : 0 < c h) : WCount B.d U β.field c h I k := by
  have he : k = (A.val ⁻¹' I).ncard := by
    let := (A.finite M.upper).fintype
    simpa only [Fintype.card_fin,Set.fintypeCard_eq_ncard] using Fintype.card_congr M.enum
  rw [he]
  exact A.count M.upper hc

def put : Frame B k :=
  ∑ j, (EuclideanSpace.proj j : E k →L[ℝ] ℝ).smulRight (A.vec (M.ix j))

def block : MatrixR k :=
  ∑ j, (EuclideanSpace.proj j : E k →L[ℝ] ℝ).smulRight (A.val (M.ix j) • axis j)

lemma put_apply (ξ : E k) : M.put ξ = ∑ j, ξ j • A.vec (M.ix j) := by simp [put]
lemma put_axis (j : Fin k) : M.put (axis j) = A.vec (M.ix j) := by
  rw [put_apply]
  simp [axis]
lemma block_apply (ξ : E k) (j : Fin k) : M.block ξ j = A.val (M.ix j) * ξ j := by
  rw [block,sum_apply]
  simp [axis,Pi.single_apply,mul_comm]
lemma block_axis (j : Fin k) : M.block (axis j) = A.val (M.ix j) • axis j := by
  ext i
  rw [block_apply]
  by_cases h : i = j
  · subst i; simp [axis]
  · simp [axis,h]

lemma get_eq (u : X B) (j : Fin k) : get β k M.put u j = A.coeff (M.ix j) u := by
  rw [get_apply,put_axis]; rfl

lemma coord (ξ : E k) (i : ℕ) :
    A.coeff i (M.put ξ) = ∑ j, ξ j * (if i = M.ix j then 1 else 0) := by
  rw [put_apply,map_sum]
  simp only [map_smul,smul_eq_mul,Spectrum.ortho]

lemma ortho : Ortho β M.put := by
  intro ξ
  ext i
  rw [get_eq,coord]
  simp [M.injective.eq_iff]

lemma outside {i : ℕ} (hi : A.val i ∉ I) (ξ : E k) : A.coeff i (M.put ξ) = 0 := by
  rw [coord]
  exact Finset.sum_eq_zero fun j _ => by
    rw [ite_eq_right (show i ≠ M.ix j from fun h => hi (h ▸ M.mem j)),mul_zero]

lemma invariant : Invariant β h A.base M.put M.block := by
  intro ξ
  rw [put_apply,put_apply,Finset.mul_sum]
  apply Acts.sum
  intro j _
  rw [block_apply,mul_smul_comm]
  convert (A.acts _).smul (ξ j) using 1
  rw [smul_smul,mul_comm]
end Band



/-- A rotating normalized frame for the cluster. -/
structure Spans (A : Spectrum β U h) (I : Set ℝ) (T : Frame B k) : Prop where
  ortho : Ortho β T
  outside : ∀ i, A.val i ∉ I → ∀ ξ, A.coeff i (T ξ) = 0
  inside : ∀ i, A.val i ∈ I → T (get β k T (A.vec i)) = A.vec i

lemma Band.spans (M : Band A I k) : Spans A I M.put := by
  refine ⟨M.ortho,fun _ hi => M.outside hi,fun i hi => ?_⟩
  obtain ⟨j,rfl⟩ := M.covers hi
  rw [← M.put_axis,M.ortho]

namespace Spans
variable (e : Spans A I T)
include e

lemma coeff_formula {i : ℕ} (hi : A.val i ∈ I) (v : X B) :
    A.coeff i v = ⟪get β k T (A.vec i),get β k T v⟫ := by
  rw [← adjoint,e.inside i hi]
  rfl

lemma zero {i : ℕ} (hi : A.val i ∈ I) (hv : get β k T v = 0) :
    A.coeff i v = 0 := by rw [e.coeff_formula hi,hv,inner_zero_right]

lemma rest_in {i : ℕ} (hi : A.val i ∈ I) (v : X B) :
    A.coeff i (rest β T v) = 0 := e.zero hi (e.ortho.rest_zero v)

lemma rest_out {i : ℕ} (hi : A.val i ∉ I) (v : X B) :
    A.coeff i (rest β T v) = A.coeff i v := by
  rw [rest_apply,map_sub,e.outside _ hi,sub_zero]

lemma complete (hv : ∀ i, A.val i ∉ I → A.coeff i v = 0) :
    T (get β k T v) = v := by
  apply sub_eq_zero.mp
  apply A.total
  intro i
  by_cases hi : A.val i ∈ I
  · rw [map_sub,e.coeff_formula hi,e.ortho,e.coeff_formula hi,sub_self]
  rw [map_sub,e.outside _ hi,hv _ hi,sub_zero]

end Spans


end Corner.Cluster
