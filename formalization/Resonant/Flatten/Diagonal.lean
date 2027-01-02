module
public import Resonant.Flatten.Smaller

/-! Reconstructing a quadratic evaluation of the Hessian except for its
normal-normal entry. Every term on the right uses only tangential C¹
derivatives. -/
@[expose] public noncomputable section
namespace Corner.Flatten
open MeasureTheory Set Filter Topology Metric TopologicalSpace TauCeti Elliptic
open scoped RealInnerProductSpace ContDiff NNReal Distributions
set_option autoImplicit false
variable {N : ℕ} {e x y v : E N} {r : ℝ}
open Physical
variable {f : Field N}

def tangEntry (e : E N) (f : Field N) (x v w : E N) :=
  ∑ i : Fin N, v i * fderiv ℝ (D f (proj e (standard i))) x w

lemma tang_eq (e : E N) (hf : ContDiffAt ℝ 2 f x) (v w : E N) :
    tangEntry e f x v w = Hess f x w (proj e v) := by
  have h := congrArg ((Hess f x w) ∘ (proj e)) (vector_sum v)
  simpa only [Function.comp_apply,map_sum,map_smul,smul_eq_mul,tangEntry,D_deriv hf] using h

lemma tang_cont (he : ‖e‖ = 1) (ht : TangentC1 e r f) {v w : E N → E N}
    (hv : ContinuousOn v (ball 0 r)) (hw : ContinuousOn w (ball 0 r)) :
    ContinuousOn (fun x => tangEntry e f x (v x) (w x)) (ball 0 r) := by
  apply continuousOn_finsetSum
  intro i _
  have h := c1_fderiv (O := B N r) (ht _ (height_proj he (standard i)))
  exact (((EuclideanSpace.proj i : E N →L[ℝ] ℝ).continuous.comp_continuousOn hv).mul
    (h.clm_apply hw))

def diagonal (e : E N) (f : Field N) (x v : E N) :=
  tangEntry e f x v v + height e v * tangEntry e f x v e

lemma diagonal_eq (e : E N) (hf : ContDiffAt ℝ 2 f x) (v) :
    Hess f x v v = diagonal e f x v + (height e v)^2 * Hess f x e e := by
  rw [diagonal,tang_eq e hf,tang_eq e hf,proj_eq,map_sub,map_sub,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul,Hess_symm hf e v]
  ring

lemma diagonal_cont (he : ‖e‖ = 1) (ht : TangentC1 e r f) {v : E N → E N}
    (hv : ContinuousOn v (ball 0 r)) :
    ContinuousOn (fun x => diagonal e f x (v x)) (ball 0 r) :=
  (tang_cont he ht hv hv).add (((height e).continuous.comp_continuousOn hv).mul
    (tang_cont he ht hv continuousOn_const))

def factor (e : E N) (L : E N →L[ℝ] E N) :=
  ∑ i : Fin N, (height e (L (standard i))) ^ 2

lemma factor_pos (he : ‖e‖ = 1) {L : E N →L[ℝ] E N} (hL : Function.Surjective L) :
    0 < factor e L := by
  have h : ∃ i, height e (L (standard i)) ≠ 0 := by
    by_contra! h
    obtain ⟨v,hv⟩ := hL e
    have hh := congrArg ((height e) ∘ L) (vector_sum v)
    simp only [Function.comp_apply,map_sum,map_smul,h,smul_zero,Finset.sum_const_zero,
      hv,height_one he] at hh
    exact zero_ne_one hh
  obtain ⟨i,hi⟩ := h
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩

lemma factor_cont {L : E N → E N →L[ℝ] E N} (h : ContinuousOn L (ball 0 r)) (e : E N) :
    ContinuousOn (fun x => factor e (L x)) (ball 0 r) :=
  continuousOn_finsetSum _ fun _ _ =>
    ((height e).continuous.comp_continuousOn (h.clm_apply continuousOn_const)).pow _

lemma lap_hess (f : Field N) (x : E N) : Lap f x = ∑ i, Hess f x (standard i) (standard i) := by
  rw [Lap,InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin N) ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply]
  simp [standard,Hess]

end Corner.Flatten
