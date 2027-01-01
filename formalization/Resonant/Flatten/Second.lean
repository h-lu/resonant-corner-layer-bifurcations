module
public import Resonant.Flatten.Equation

/-! The only missing entry of the Hessian is in the normal direction.
If that entry extends continuously from the upper side, evenness and
the H² estimate suffice to recover C² on the entire patch. -/
@[expose] public noncomputable section
namespace Corner.Flatten
open MeasureTheory Set Filter Topology Metric TopologicalSpace TauCeti Elliptic
open scoped RealInnerProductSpace ContDiff NNReal Distributions
set_option autoImplicit false
variable {N : ℕ} {e x y v : E N} {r : ℝ}
open Physical
variable {f H : Field N} {O : Opens (E N)}

def D (f : Field N) (v x : E N) := fderiv ℝ f x v
def Hess (f : Field N) (x : E N) := fderiv ℝ (fderiv ℝ f) x

lemma D_grad (f : Field N) (v x : E N) : D f v x = ⟪gradient f x,v⟫ :=
  (inner_gradient_left ..).symm

lemma D_smooth (hf : ContDiffAt ℝ 2 f x) (v) : ContDiffAt ℝ 1 (D f v) x :=
  (hf.fderiv_right (by decide : (1:ℕ∞ω)+1 ≤ 2)).clm_apply contDiffAt_const

lemma D_deriv (hf : ContDiffAt ℝ 2 f x) (v w) :
    fderiv ℝ (D f v) x w = Hess f x w v := by
  have h := (hf.fderiv_right (by decide : (1:ℕ∞ω)+1 ≤ 2)).differentiableAt (by decide)
  unfold D Hess
  rw [(h.hasFDerivAt.clm_apply (hasFDerivAt_const v x)).fderiv]
  simp

lemma Hess_symm (hf : ContDiffAt ℝ 2 f x) (v w) :
    Hess f x v w = Hess f x w v :=
  (hf.isSymmSndFDerivAt (by simp)).eq v w

def TangentC1 (e : E N) (r : ℝ) (f : Field N) :=
  ∀ v, height e v = 0 → ContDiffOn ℝ 1 (D f v) (ball 0 r)

lemma c2_of_normal (h : ContDiffOn ℝ 1 f (ball 0 r)) (ht : TangentC1 e r f)
    (he : ‖e‖ = 1) (hn : ContDiffOn ℝ 1 (D f e) (ball 0 r)) :
    ContDiffOn ℝ 2 f (ball 0 r) := by
  change ContDiffOn ℝ ((1 : ℕ∞ω) + 1) f _
  rw [contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball,contDiffOn_clm_apply]
  refine ⟨h.differentiableOn (by decide),by simp,fun v => ?_⟩
  refine ((ht _ (height_proj he v)).add ((contDiffOn_const (c := height e v)).mul hn)).congr ?_
  intro x _
  simpa only [D, map_add,map_smul,smul_eq_mul] using
    (congrArg (fderiv ℝ f x) (proj_add e v)).symm

lemma c1_fderiv (h : ContDiffOn ℝ 1 f (O : Set (E N))) :
    ContinuousOn (fderiv ℝ f) (O : Set (E N)) := by
  intro x hx
  exact ((h.contDiffAt (O.isOpen.mem_nhds hx)).fderiv_right
    (by decide : (0 : ℕ∞ω) + 1 ≤ 1)).continuousAt.continuousWithinAt

def mixed (e : E N) (f H : Field N) (v x : E N) :=
  fderiv ℝ (D f (proj e v)) x e + height e v * H x

lemma mixed_cont (he : ‖e‖ = 1) (ht : TangentC1 e r f)
    (hH : ContinuousOn H (ball 0 r)) (v : E N) : ContinuousOn (mixed e f H v) (ball 0 r) :=
  ((c1_fderiv (O := B N r) (ht _ (height_proj he v))).clm_apply continuousOn_const).add
    (continuousOn_const.mul hH)

lemma mixed_eq (hf : ContDiffAt ℝ 2 f x) (hH : Hess f x e e = H x) (v : E N) :
    fderiv ℝ (D f e) x v = mixed e f H v x := by
  rw [D_deriv hf,Hess_symm hf v e,mixed,D_deriv hf,← hH]
  simpa only [map_add,map_smul,smul_eq_mul] using (congrArg (Hess f x e) (proj_add e v)).symm

def assemble (g : E N → Field N) (x : E N) : E N →L[ℝ] ℝ :=
  ∑ i : Fin N, g (standard i) x • (EuclideanSpace.proj i : E N →L[ℝ] ℝ)

lemma assemble_cont {g : E N → Field N} (h : ∀ v, ContinuousOn (g v) (ball 0 r)) :
    ContinuousOn (assemble g) (ball 0 r) :=
  continuousOn_finsetSum _ fun _ _ => (h _).smul continuousOn_const

lemma assemble_eq {g : E N → Field N} {L : E N →L[ℝ] ℝ}
    (h : ∀ v, L v = g v x) : L = assemble g x := by
  ext v
  have hh := congrArg L (vector_sum v)
  simp only [map_sum,map_smul,smul_eq_mul] at hh
  rw [← hh]
  simp [assemble,h,mul_comm]

end Corner.Flatten
