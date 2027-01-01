module
public import Resonant.Cluster.Rotate
public import Resonant.Cluster.Polynomial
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
section
variable {R W : Type} [NormedAddCommGroup R] [NormedSpace ℝ R]
    [NormedAddCommGroup W] [NormedSpace ℝ W]

def push (K : R →L[ℝ] W) (A : W →L[ℝ] W →L[ℝ] R) : Bil W :=
  (ContinuousLinearMap.compL ℝ W R W K).comp A

lemma push_apply (K : R →L[ℝ] W) (A : W →L[ℝ] W →L[ℝ] R) (x y : W) :
    push K A x y = K (A x y) := rfl

end

def incoming (B : Base N) (k : ℕ) : X B →L[ℝ] Step B k →L[ℝ] Frame B k :=
  (product B k).bilinearComp (ContinuousLinearMap.id ℝ (X B))
    (ContinuousLinearMap.fst ℝ (Frame B k) (MatrixR k))

def affine (K : Correction B k) : X B →L[ℝ] Endo (Step B k) :=
  let L : Frame B k →L[ℝ] Step B k := K.comp (ContinuousLinearMap.inr ℝ (MatrixR k) (Frame B k))
  (ContinuousLinearMap.compL ℝ (Step B k) (Frame B k) (Step B k) L).comp
    (incoming B k)

def linear (K : Correction B k) (T : Frame B k) : X B →L[ℝ] Step B k :=
  (K.comp (ContinuousLinearMap.inr ℝ (MatrixR k) (Frame B k))).comp ((product B k).flip T)

def quadratic (β : Weight B) (K : Correction B k) : Bil (Step B k) :=
  let P := ContinuousLinearMap.fst ℝ (Frame B k) (MatrixR k)
  let Q := ContinuousLinearMap.snd ℝ (Frame B k) (MatrixR k)
  push (W := Step B k) (R := MatrixR k) (K.comp (ContinuousLinearMap.inl ℝ (MatrixR k) (Frame B k)))
    ((gram β k).bilinearComp P P) -
  push (W := Step B k) (R := Frame B k) (K.comp (ContinuousLinearMap.inr ℝ (MatrixR k) (Frame B k)))
    ((ContinuousLinearMap.compL ℝ (E k) (E k) (X B)).bilinearComp P Q)

lemma model_eq (β : Weight B) (K : Correction B k) (T : Frame B k) (q : X B) (x : Step B k) :
    linear K T q + (affine K q x + quadratic β K x x) =
    K (gram β k x.1 x.1,product B k q (T+x.1) - x.1.comp x.2) := by
  change K (0,product B k q T) + (K (0,product B k q x.1) +
    (K (gram β k x.1 x.1,0) - K (0,x.1.comp x.2))) = _
  rw [← map_sub,← map_add,← map_add,map_add (product B k q)]
  simp only [Prod.mk_add_mk,Prod.mk_sub_mk,sub_zero,zero_sub,zero_add,← sub_eq_add_neg,add_sub_assoc]


end Corner.Cluster
