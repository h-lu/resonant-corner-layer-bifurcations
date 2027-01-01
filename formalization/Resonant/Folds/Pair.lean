module
public import Resonant.Folds.Nondegenerate
public import TauCeti.Analysis.Fredholm.Prod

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


lemma fst_fredholm (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] :
    (ContinuousLinearMap.fst ℝ P ℝ).IsFredholm := by
  let A := ContinuousLinearMap.fst ℝ P ℝ
  have hr : Function.RightInverse (ContinuousLinearMap.inl ℝ P ℝ) A := fun _ => rfl
  refine (hr.surjective.isFredholm_iff A).mpr
    ⟨isOpenMap_fst.isQuotientMap continuous_fst hr.surjective,
      A.closedComplemented_ker_of_rightInverse _ hr,?_⟩
  rw [show A.ker = (LinearMap.inr ℝ P ℝ).range from LinearMap.ker_fst ..]
  exact Module.Finite.range _

abbrev YY (B : Base N) := Y B × Y B

def both (z : X B) (x : YY B) := ((aug z x.1, aug z x.2),x.1.1 - x.2.1)
def Jboth (z : X B) (x : YY B) := fderiv ℝ (both z) x

lemma both_smooth (z : X B) : ContDiff ℝ ∞ (both z) := by
  change ContDiff ℝ ∞ (fun p : YY B => ((aug z p.1,aug z p.2),p.1.1-p.2.1))
  exact (((smooth_aug z).comp contDiff_fst).prodMk
    ((smooth_aug z).comp contDiff_snd)).prodMk (contDiff_fst.fst.sub contDiff_snd.fst)

lemma Jboth_apply (z : X B) (p p' q q' : Y B) :
    Jboth z (p,p') (q,q') = ((Jaug z p q,Jaug z p' q'),q.1-q'.1) := by
  have h := ((smooth_aug z).differentiable (by simp) p).hasFDerivAt.hasLineDerivAt q
  have h' := ((smooth_aug z).differentiable (by simp) p').hasFDerivAt.hasLineDerivAt q'
  have hj : HasDerivAt (fun t : ℝ => both z ((p,p') + t • (q,q')))
      (Jboth z (p,p') (q,q')) 0 :=
    ((both_smooth z).differentiable (by simp) _).hasFDerivAt.hasLineDerivAt _
  change HasDerivAt (fun t : ℝ => aug z (p+t • q)) (Jaug z p q) 0 at h
  change HasDerivAt (fun t : ℝ => aug z (p'+t • q')) (Jaug z p' q') 0 at h'
  exact hj.unique ((h.prodMk h').prodMk ((affine p.1 q.1).sub (affine p'.1 q'.1)))

lemma both_fredholm (hp : root z p) (hp' : root z p') :
    (Jboth z (p,p')).IsFredholm := by
  apply (fst_fredholm (YY B)).comp_iff_right.mp
  have h : (ContinuousLinearMap.fst ℝ (YY B) ℝ).comp (Jboth z (p,p')) =
      (Jaug z p).prodMap (Jaug z p') := by
    apply ContinuousLinearMap.ext
    rintro ⟨q,q'⟩
    rw [ContinuousLinearMap.comp_apply,Jboth_apply]
    rfl
  rw [h]
  exact (Jaug_fredholm z hp.pos).1.prodMap (Jaug_fredholm z hp'.pos).1

lemma both_not_onto (hp : reg z p) (hp' : reg z p') :
    ¬ Function.Surjective (Jboth z (p,p')) := by
  intro h
  obtain ⟨⟨q,q'⟩,he⟩ := h ((0,0),1)
  rw [Jboth_apply] at he
  obtain ⟨he',h3⟩ := Prod.mk.inj he
  obtain ⟨h1,h2⟩ := Prod.mk.inj he'
  rw [hp.inv.injective (h1.trans (map_zero _).symm),
    hp'.inv.injective (h2.trans (map_zero _).symm)] at h3
  simp at h3

def dat (z r : X B) : Y B := (0,-((2:ℝ) • S B ((gap B+z)*r)),0)

lemma diff_data (p : Y B) (z r : X B) :
    HasDerivAt (fun t : ℝ => aug (z + t • r) p) (dat z r) 0 :=
  aug_data _ _ _ _ _

lemma diff_both (p p' : Y B) (z r : X B) :
    HasDerivAt (fun t : ℝ => both (z + t • r) (p,p')) ((dat z r,dat z r),0) 0 :=
  ((diff_data p z r).prodMk (diff_data p' z r)).prodMk (hasDerivAt_const _ _)


end Corner.Folds

