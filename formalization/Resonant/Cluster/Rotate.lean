module
public import Resonant.Cluster.Correct
public import Resonant.Cluster.Interval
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
open Away Isolate
variable {l : Levels k} {Y Z : Frame B k} {C M : MatrixR k}
def gram (β : Weight B) (k : ℕ) : Frame B k →L[ℝ] Frame B k →L[ℝ] MatrixR k :=
  (-(1/2:ℝ)) • ((ContinuousLinearMap.compL ℝ (E k) (X B) (E k)).comp (get β k))

def product (B : Base N) (k : ℕ) : X B →L[ℝ] Frame B k →L[ℝ] Frame B k :=
  (ContinuousLinearMap.compL ℝ (E k) (X B) (X B)).comp (ContinuousLinearMap.mul ℝ (X B))

lemma product_apply (q : X B) (Y : Frame B k) (ξ : E k) :
    product B k q Y ξ = q * Y ξ := rfl

lemma gram_apply (β : Weight B) (Y : Frame B k) (ξ : E k) :
    gram β k Y Y ξ = (-(1/2:ℝ)) • get β k Y (Y ξ) := rfl

lemma ortho_add (ho : Ortho β T)
    (he : ∀ ξ, get β k T (Y ξ) = gram β k Y Y ξ) : Ortho β (T+Y) := by
  intro ξ
  apply ext_inner_left ℝ
  intro η
  rw [← adjoint,add_apply,add_apply,map_add β.mass,add_apply,map_add,map_add,
    ho.inner,β.comm (Y η) (T ξ),adjoint β T,adjoint β T,he,he,gram_apply,gram_apply,
    real_inner_smul_right,real_inner_smul_right,← adjoint,← adjoint,β.comm (Y ξ) (Y η)]
  ring

def Rotates (β : Weight B) (h : ℝ) (u : X B) (T : Frame B k) (D : MatrixR k)
    (l : Levels k) (q : X B) (Y : Frame B k) (M : MatrixR k) :=
  (Y,M) = correct β h u T D l (gram β k Y Y,product B k q (T+Y) - Y.comp M)

lemma Rotates.ortho (he : Rotates β h u T D l q Y M) (H : Center β h u T D l a) :
    Ortho β (T+Y) :=
  ortho_add H.gap.ortho (H.correct_get he)

lemma Rotates.invariant (he : Rotates β h u T D l q Y M) (H : Center β h u T D l a)
    (ht : Transport β h u t w q r) :
    Invariant β t w (T+Y) (r • (D+M)) := by
  intro ξ
  have hx := (H.gap.inv ξ).add (H.correct_acts he ξ)
  rw [← mul_add,ht] at hx
  rw [smul_apply,map_smul]
  convert hx using 1
  congr 3
  simp only [add_apply,sub_apply,map_add,ContinuousLinearMap.comp_apply,product_apply,mul_add]
  abel


end Corner.Cluster
