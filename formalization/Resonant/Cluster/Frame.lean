module
public import Resonant.Cluster.Basis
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

abbrev Frame (B : Base N) (k : ℕ) := E k →L[ℝ] X B
abbrev MatrixR (k : ℕ) := E k →L[ℝ] E k
abbrev Op (B : Base N) := X B →L[ℝ] X B

def axis (j : Fin k) : E k := EuclideanSpace.single j 1

lemma inner_axis (ξ : E k) (i : Fin k) : ⟪axis i,ξ⟫ = ξ i := by
  simp [dotE,axis]

lemma split_axis (ξ : E k) : ∑ i : Fin k, ξ i • axis i = ξ := by
  apply ext_inner_right ℝ
  intro η
  rw [sum_inner,dotE ξ η]
  simp only [real_inner_smul_left,inner_axis]

def get (β : Weight B) (k : ℕ) : Frame B k →L[ℝ] X B →L[ℝ] E k :=
  let L := (InnerProductSpace.toDual ℝ (E k)).symm.toContinuousLinearMap
  (ContinuousLinearMap.compL ℝ (X B) (E k →L[ℝ] ℝ) (E k) L).comp
    (β.mass.precompL (E k))

def projection (β : Weight B) (T : Frame B k) : Op B := T.comp (get β k T)
def rest (β : Weight B) (T : Frame B k) : Op B :=
  ContinuousLinearMap.id ℝ _ - projection β T

variable {T : Frame B k} {D : MatrixR k}

lemma adjoint (β : Weight B) (T : Frame B k) (ξ : E k) (v : X B) :
    β.mass (T ξ) v = ⟪ξ,get β k T v⟫ := by
  rw [real_inner_comm]
  exact (InnerProductSpace.toDual_symm_apply (x := ξ) (y := β.mass.precompL (E k) T v)).symm

lemma get_apply (β : Weight B) (T : Frame B k) (u : X B) (i : Fin k) :
    get β k T u i = β.mass (T (axis i)) u := by
  rw [adjoint,inner_axis]

lemma cols (T : Frame B k) (ξ : E k) : T ξ = ∑ i, ξ i • T (axis i) := by
  conv_lhs => rw [← split_axis ξ,map_sum]
  simp only [map_smul]

lemma rest_apply (β : Weight B) (T : Frame B k) (u : X B) :
    rest β T u = u - T (get β k T u) := rfl

def Ortho (β : Weight B) (T : Frame B k) := ∀ ξ, get β k T (T ξ) = ξ

def Invariant (β : Weight B) (h : ℝ) (u : X B) (T : Frame B k) (D : MatrixR k) :=
  ∀ ξ, Acts h u (T ξ) (β.density * T (D ξ))

lemma Ortho.inner (ho : Ortho β T) (ξ η : E k) :
    β.mass (T ξ) (T η) = ⟪ξ,η⟫ := by rw [adjoint,ho]

lemma Ortho.norm (ho : Ortho β T) (ξ : E k) : β.mass (T ξ) (T ξ) = ‖ξ‖^2 := by
  rw [ho.inner,real_inner_self_eq_norm_sq]

lemma Ortho.inj (ho : Ortho β T) : Function.Injective T := Function.LeftInverse.injective ho

lemma Ortho.rest_zero (ho : Ortho β T) (u : X B) :
    get β k T (rest β T u) = 0 := by rw [rest_apply,map_sub,ho,sub_self]

lemma Invariant.symmetric (he : Invariant β h u T D) (hh : 0 < h) (ho : Ortho β T) :
    LinearMap.IsSymmetric D.toLinearMap := by
  intro ξ η
  have he := (he ξ).symm (he η) hh
  rw [← β.mass_left,← pair_mul,← β.mass_left,ho.inner,ho.inner] at he
  exact he


end Corner.Cluster
