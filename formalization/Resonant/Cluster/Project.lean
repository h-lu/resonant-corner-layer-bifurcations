module
public import Resonant.Cluster.Inertia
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
variable {Lw : Band A (Iio 0 \ I) m} {C : Resolution B h g}
    {Z : Frame B k} {M : MatrixR k}
def right (β : Weight B) (h : ℝ) (u : X B) (T : Frame B k) (D : MatrixR k) : Op B :=
  (green β h u T D 0).comp (ContinuousLinearMap.mul ℝ (X B) β.square)

def result (β : Weight B) (T : Frame B k) (D : MatrixR k) (s : ℝ)
    (ξ : E k) (f : X B) :=
  D ξ + take β T s (β.square*f)

def BlockEq (β : Weight B) (h : ℝ) (u : X B) (T : Frame B k) (s : ℝ)
    (v p : X B) (ξ η : E k) :=
  take β T s v = ξ ∧ Acts h u v (β.density * put T s η - p)

lemma take_apply (β : Weight B) (T : Frame B k) (s : ℝ) (v : X B) :
    take β T s v = s • get β k T v := rfl

lemma put_apply (T : Frame B k) (s : ℝ) (ξ : E k) :
    put T s ξ = s⁻¹ • T ξ := rfl

lemma Invariant.put (H : Invariant β h u T D) (s : ℝ) (ξ : E k) :
    Acts h u (put T s ξ) (β.density * put T s (D ξ)) := by
  rw [put_apply,put_apply,mul_smul_comm]
  exact (H ξ).smul s⁻¹

namespace Gap
variable (G : Gap β h u T D 0 a)
include G

lemma project_eq (hs : s ≠ 0) (he : w + right β h u T D p = put T s ξ) :
    BlockEq β h u T s w p ξ (result β T D s ξ p) := by
  have ht : w = put T s ξ - green β h u T D 0 (β.square*p) :=
    eq_sub_of_add_eq he
  rw [ht]
  constructor
  · rw [map_sub,duality hs G.ortho,take_apply,G.orth,smul_zero,sub_zero]
  have hh := (G.inv.put s ξ).sub (G.solves (β.square*p))
  rw [zero_smul,add_zero,rest_apply,mul_sub,β.cancel'] at hh
  rw [result,map_add,projected β T hs,mul_add]
  convert hh using 1
  abel

lemma back (hs : s ≠ 0) (he : Acts h u w (-p)) :
    w + right β h u T D p = put T s (take β T s w) ∧
      result β T D s (take β T s w) p = 0 := by
  have h₁ : Acts h u w (β.density * (-(β.square*p))) := by
    rwa [mul_neg,β.cancel']
  have hk := G.inv.project G.pos G.ortho h₁
  rw [map_neg] at hk
  refine ⟨?_,?_⟩
  · rw [projected β T hs,add_comm,← eq_sub_iff_add_eq]
    symm
    have hr := G.inv.remainder G.pos G.ortho h₁
    rw [map_neg,mul_neg] at hr
    have hx := (Acts.zero h u).sub hr
    rw [rest_apply,zero_sub,zero_sub,neg_neg,neg_sub] at hx
    apply G.unique (p := β.square*p) (by rw [map_sub,G.ortho,sub_self])
    rwa [zero_smul,add_zero,rest_apply]
  · rw [result,take_apply,take_apply,map_smul,← hk,smul_neg,neg_add_cancel]
end Gap


end Corner.Cluster
