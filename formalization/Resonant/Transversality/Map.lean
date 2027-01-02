module
public import Resonant.Folds.Residual

@[expose] public noncomputable section
namespace Corner.Transversality
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 550000
open scoped ContDiff
open MeasureTheory TopologicalSpace TauCeti Physical Nonlinear Folds
open scoped RealInnerProductSpace
variable {N : ℕ} {d : Data N} {B : Base N} {x y : E N} {D K U : Set (E N)} {p f g φ : Field N}
  {i j n M : ℕ} {a b k h r s t R C ε : ℝ} {u v w z : X B} {H : ℕ → ℝ}
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {π : Z →L[ℝ] X B} {c : Z}


/-- The same scalar coordinate describes the moving parameter (k = 1, b = 0)
and a fixed slice (k = 0, b = h³). On fixed slices its derivative vanishes. -/
def source (a : ℝ) (u z : X B) := a • u + (gap B + 0)^2 - (u-z)^2
def equation (a : ℝ) (u z : X B) := a • u - S B (source a u z)
def path (k b : ℝ) (z : X B) (q : X B × ℝ) := equation (k*q.2+b) q.1 z
def diff (k b : ℝ) (z : X B) (q : X B × ℝ) := fderiv ℝ (path k b z) q
def family (k b : ℝ) (z : X B) (π : Z →L[ℝ] X B) (q : (X B × ℝ) × Z) :=
  path k b (z+π q.2) q.1

lemma equation_mean (a : ℝ) (u : X B) : equation a u (mean B) = eqn a u 0 := rfl

lemma smooth_path (k b : ℝ) (z : X B) : ContDiff ℝ ∞ (path k b z) := by
  change ContDiff ℝ ∞ (fun q : X B × ℝ => path k b z q)
  unfold path equation source
  fun_prop

lemma slices (k b : ℝ) (z : X B) (π : Z →L[ℝ] X B) : Slices univ univ (family k b z π) := by
  apply slices_of_smooth
  unfold family path equation source
  fun_prop

lemma diff_apply (k b t : ℝ) (u w : X B) (s : ℝ) :
    diff k b (mean B) (u,t) (w,s) = L (k*t+b) u w + (k*s) • Folds.D u := by
  have hd : HasDerivAt (fun r : ℝ => path k b (mean B) ((u,t)+r • (w,s)))
      (diff k b (mean B) (u,t) (w,s)) 0 :=
    ((smooth_path k b _).differentiable (by simp) _).hasFDerivAt.hasLineDerivAt _
  have h := deriv_eqn (((affine t s).const_mul k).add_const b) (affine u w)
    (hasDerivAt_const (0:ℝ) (0:X B))
  simpa using hd.unique h

lemma diff_fredholm (ha : 0 < k*t+b) (u : X B) :
    (diff k b (mean B) (u,t)).IsFredholm := by
  let A := (L (k*t+b) u).comp (ContinuousLinearMap.fst ℝ (X B) ℝ)
  have hc : IsCompactOperator (diff k b (mean B) (u,t) - A) := by
    convert smul_compact (k • ContinuousLinearMap.snd ℝ (X B) ℝ) (Folds.D u) using 1
    funext q
    obtain ⟨w,s⟩ := q
    change diff k b (mean B) (u,t) (w,s) - L (k*t+b) u w = (k*s) • Folds.D u
    rw [diff_apply,add_sub_cancel_left]
  have h := ((L_fredholm ha u).1.comp (fst_fredholm (X B))).add_of_isCompactOperator hc
  change (A + (diff k b (mean B) (u,t) - A)).IsFredholm at h
  rwa [add_sub_cancel] at h

def variation (u z v : X B) := -((2:ℝ) • S B ((u-z)*v))

lemma diff_mean (a : ℝ) (u z v : X B) :
    HasDerivAt (fun r : ℝ => equation a u (z+r • v)) (variation u z v) 0 := by
  have hd := (hasDerivAt_const (0:ℝ) (a • u)).sub ((S B).hasFDerivAt.comp_hasDerivAt _
    ((hasDerivAt_const (0:ℝ) (a • u + (gap B+0)^2)).sub
      (deriv_sq ((hasDerivAt_const (0:ℝ) u).sub (affine z v)))))
  simp only [equation,source,Pi.sub_apply,zero_smul,add_zero,zero_sub,mul_neg,smul_neg,neg_neg,map_smul,variation] at hd ⊢
  exact hd

end Corner.Transversality
