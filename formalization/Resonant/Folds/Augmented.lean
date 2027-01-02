module
public import Resonant.Folds.Range
public import Resonant.Folds.Derivatives

@[expose] public noncomputable section
namespace Corner.Folds
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti Physical Nonlinear
open scoped ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {N : ℕ}
variable {B : Base N} {x y : E N} {f g : Field N} {u v w : X B} {h a : ℝ}
variable {φ : Field N} {μ : ℝ} {z : X B}
variable {K U : Set (E N)}
variable {p p' : Y B} {r : X B} {b : ℝ}


lemma root_iff (z : X B) (p : Y B) : root z p ↔
    0 < p.1 ∧ pair B p.2.2 p.2.2 = 1 ∧ eqn p.1 p.2.1 z = 0 ∧ L p.1 p.2.1 p.2.2 = 0 := by
  simp [root,aug,Prod.ext_iff,sub_eq_zero]

lemma root.pos (h : root z p) : 0 < p.1 := h.1
lemma root.norm (h : root z p) : pair B p.2.2 p.2.2 = 1 := ((root_iff z p).mp h).2.1
lemma root.eqn (h : root z p) : eqn p.1 p.2.1 z = 0 := ((root_iff z p).mp h).2.2.1
lemma root.ker (h : root z p) : L p.1 p.2.1 p.2.2 = 0 := ((root_iff z p).mp h).2.2.2
lemma root.ne (h : root z p) : p.2.2 ≠ 0 := by
  intro hz
  have hn := h.norm
  simp [hz] at hn

lemma from_S {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (u : X B) (f : A →L[ℝ] X B) : IsCompactOperator (fun x => S B (u*f x)) :=
  (S_compact B).comp_clm ((ContinuousLinearMap.mul ℝ (X B) u).comp f)

lemma Jaug_compact (z : X B) (p : Y B) :
    IsCompactOperator (Jaug z p - p.1 • ContinuousLinearMap.id ℝ (Y B)) := by
  let e := ContinuousLinearMap.fst ℝ ℝ (X B × X B)
  let P := ContinuousLinearMap.snd ℝ ℝ (X B × X B)
  let i := (ContinuousLinearMap.fst ℝ (X B) (X B)).comp P
  let j := (ContinuousLinearMap.snd ℝ (X B) (X B)).comp P
  let T : Y B →L[ℝ] ℝ := (2:ℝ) • (pair B p.2.2).comp j - p.1 • e
  have h0 := isCompactOperator_of_locallyCompactSpace_dom T
  have h1 := (from_S (V p.1 p.2.1) i).neg.add (smul_compact e (D p.2.1))
  have h2 := ((from_S (V p.1 p.2.1) j).neg.add ((from_S p.2.2 i).smul (2:ℝ))).add
    (smul_compact e (D p.2.2))
  convert prod_compact h0 (prod_compact h1 h2) using 1
  funext x
  rcases p with ⟨a,u,v⟩
  rcases x with ⟨b,w,r⟩
  simp only [sub_apply,smul_apply,
    ContinuousLinearMap.id_apply,Jaug_apply,Pi.add_apply,Pi.neg_apply,Pi.smul_apply,
    Prod.mk_sub_mk,Prod.smul_mk,T,i,j,e,P,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd',smul_eq_mul,L_apply,
    Prod.mk.injEq]
  exact ⟨trivial,by abel,by abel⟩

lemma Jaug_fredholm (z : X B) (hp : 0 < p.1) :
    (Jaug z p).IsFredholm ∧ (Jaug z p).index = 0 :=
  fredholm hp (Jaug_compact z p)

lemma Jaug_invertible (h : root z p) (hs : Function.Surjective (Jaug z p)) :
    (Jaug z p).IsInvertible :=
  onto_inv (Jaug_fredholm z h.pos).1 (Jaug_fredholm z h.pos).2 hs


end Corner.Folds

