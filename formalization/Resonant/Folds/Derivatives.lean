module
public import Resonant.Folds.Propagation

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


lemma affine {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (x v : Y) :
    HasDerivAt (fun r : ℝ => x + r • v) v 0 := by
  simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x

section
variable {t b : ℝ} {A : ℝ → ℝ} {P Q R : ℝ → X B} {r : X B}

lemma deriv_D (hp : HasDerivAt P u t) : HasDerivAt (fun x => D (P x)) (D u) t :=
  hp.sub ((S B).hasFDerivAt.comp_hasDerivAt _ hp)

lemma deriv_sq (hp : HasDerivAt P u t) :
    HasDerivAt (fun x => P x^2) ((2:ℝ) • (P t * u)) t := by
  have h := hp.mul hp
  rw [mul_comm u,← two_smul ℝ] at h
  simp only [pow_two]
  exact h

lemma deriv_pair (hp : HasDerivAt P v t) :
    HasDerivAt (fun x => pair B (P x) (P x) - 1) (2*pair B (P t) v) t := by
  have h := ContinuousLinearMap.hasDerivAt_of_bilinear (B := pair B) (u := P) (v := P)
    (fun _ => hp) (fun _ => hp)
  rw [pair_comm v,← two_mul] at h
  exact h.sub_const 1

lemma deriv_eqn (ha : HasDerivAt A b t) (hp : HasDerivAt P u t) (hq : HasDerivAt Q v t) :
    HasDerivAt (fun x => eqn (A x) (P x) (Q x))
      (L (A t) (P t) u + b • D (P t) - (2:ℝ) • S B ((gap B + Q t) * v)) t := by
  have h1 := (ha.smul (deriv_D hp)).add ((S B).hasFDerivAt.comp_hasDerivAt _
    ((deriv_sq (hp.sub_const (mean B))).sub (deriv_sq (hq.const_add (gap B)))))
  rw [map_sub,map_smul,map_smul] at h1
  simp only [eqn_explicit,L_explicit]
  convert h1 using 1 <;> first | rfl | abel

lemma deriv_L (ha : HasDerivAt A b t) (hp : HasDerivAt P u t) (hr : HasDerivAt R r t) :
    HasDerivAt (fun x => L (A x) (P x) (R x))
      (L (A t) (P t) r + (2:ℝ) • S B (R t * u) + b • D (R t)) t := by
  have h1 := (ha.smul (deriv_D hr)).add (HasDerivAt.const_smul (2:ℝ)
    ((S B).hasFDerivAt.comp_hasDerivAt _ ((hp.sub_const (mean B)).mul hr)))
  rw [map_add,mul_comm u,smul_add] at h1
  simp only [L_explicit]
  convert h1 using 1 <;> first | rfl | abel

end

abbrev Y (B : Base N) := ℝ × X B × X B

def aug (z : X B) (p : Y B) : Y B :=
  (pair B p.2.2 p.2.2 - 1,eqn p.1 p.2.1 z,L p.1 p.2.1 p.2.2)

def root (z : X B) (p : Y B) := 0 < p.1 ∧ aug z p = 0
def Jaug (z : X B) (p : Y B) := fderiv ℝ (aug z) p

lemma aug_smooth (B : Base N) : ContDiff ℝ ∞ (fun p : Y B × X B => aug p.2 p.1) := by
  simp only [aug,eqn,rhs,L_apply,V]
  fun_prop

lemma smooth_aug (z : X B) : ContDiff ℝ ∞ (aug z) := by
  change ContDiff ℝ ∞ (fun p : Y B => aug z p)
  simp only [aug,eqn,rhs,L_apply,V]
  fun_prop

lemma Jaug_apply (a : ℝ) (u v z : X B) (b : ℝ) (w r : X B) :
    Jaug z (a,u,v) (b,w,r) =
      (2*pair B v r, L a u w + b • D u,
        L a u r + (2:ℝ) • S B (v*w) + b • D v) := by
  have hd : HasDerivAt (fun t : ℝ => aug z ((a,u,v) + t • (b,w,r)))
      (Jaug z (a,u,v) (b,w,r)) 0 :=
    ((smooth_aug z).differentiable (by simp) _).hasFDerivAt.hasLineDerivAt _
  have h := (deriv_pair (affine v r)).prodMk
    ((deriv_eqn (affine a b) (affine u w) (hasDerivAt_const (0:ℝ) z)).prodMk
      (deriv_L (affine a b) (affine u w) (affine v r)))
  simpa using hd.unique h

lemma aug_data (a : ℝ) (u v z r : X B) :
    HasDerivAt (fun t : ℝ => aug (z + t • r) (a,u,v))
      (0,-((2:ℝ) • S B ((gap B+z)*r)),0) 0 := by
  have h := (hasDerivAt_const (0:ℝ) (pair B v v - 1)).prodMk
    ((deriv_eqn (hasDerivAt_const (0:ℝ) a) (hasDerivAt_const (0:ℝ) u) (affine z r)).prodMk
      (hasDerivAt_const (0:ℝ) (L a u v)))
  simpa [aug] using h


end Corner.Folds

