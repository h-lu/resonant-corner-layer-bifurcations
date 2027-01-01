module
public import Corner.Basic

@[expose] public noncomputable section
namespace Corner.NormalODE
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {N i j k l : ℕ} {d : Data N} {y : E N} {g : Field N}


abbrev axis (b : Fin N) : E N := EuclideanSpace.single b 1

lemma decompose (y : E N) : ∑ b, y b • axis b = y := by
  simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply,axis]
    using (EuclideanSpace.basisFun (Fin N) ℝ).sum_repr y

def pr (d : Data N) (y : E N) : E N →ₗ[ℝ] E N where
  toFun := project d y
  map_add' := by
    intro v w
    simp only [project,inner_add_right,add_smul]
    abel
  map_smul' := by
    intro c v
    simp only [project,real_inner_smul_right,RingHom.id_apply,smul_sub,smul_smul]

lemma pr_idem (d : Data N) (y v : E N) :
    project d y (project d y v) = project d y v := by
  by_cases hz : d.κ y = 0
  · simp [project,Data.normal,hz]
  have hu : ‖d.normal y‖ = 1 := by
    rw [Data.normal,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_nonneg
      (show 0 ≤ d.κ y from norm_nonneg _)]
    exact inv_mul_cancel₀ hz
  simp [project,inner_sub_right,real_inner_smul_right,hu]

def wt (d : Data N) (v : Fin i → E N) (J : Fin i → Fin N) (y : E N) :=
  ∏ a, project d y (v a) (J a)

abbrev Tensor (N i : ℕ) := (Fin i → E N) →ₘₗ[ℝ] ℝ

/-- Express a tensor on projected arguments in the fixed ambient basis. -/
lemma expand_proj (d : Data N) (y : E N) (T : Tensor N i) (v : Fin i → E N) :
    T (fun a => project d y (v a)) =
      ∑ J, wt d v J y * T (fun a => axis (J a)) := by
  have h := T.map_sum (α := fun _ => Fin N)
    (fun a b => project d y (v a) b • axis b)
  simp only [decompose] at h
  rw [h]
  refine Finset.sum_congr rfl fun J _ => ?_
  exact T.map_smul_univ (fun a => project d y (v a) (J a)) (fun a => axis (J a))

def frame (d : Data N) (g : Field N) : (i : ℕ) → E N → Tensor N i
  | 0, y => MultilinearMap.constOfIsEmpty (RingHom.id ℝ) _ (g y)
  | i+1, y => ∑ J : Fin i → Fin N,
    (MultilinearMap.mkPiAlgebra ℝ (Fin (i+1)) ℝ).compLinearMap
      (Fin.cons (α := fun _ => E N →ₗ[ℝ] ℝ)
        ((fderiv ℝ (fun z => frame d g i z (fun a => axis (J a))) y).toLinearMap.comp (pr d y))
        (fun a => (EuclideanSpace.proj (𝕜 := ℝ) (J a)).toLinearMap.comp (pr d y)))

lemma frame_succ (d : Data N) (g : Field N) (y : E N) (v : Fin (i+1) → E N) :
    frame d g (i+1) y v = ∑ J, wt d (fun a : Fin i => v a.succ) J y *
      fderiv ℝ (fun z => frame d g i z (fun a => axis (J a))) y (project d y (v 0)) := by
  rw [frame,sum_apply]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [MultilinearMap.compLinearMap_apply,MultilinearMap.mkPiAlgebra_apply,
    Fin.prod_univ_succ, mul_comm]
  simp only [Fin.cons_zero,Fin.cons_succ]
  rfl


lemma pr_smooth {r : ℕ∞ω} (hn : ContDiffAt ℝ r d.normal y) (v : E N) :
    ContDiffAt ℝ r (fun z => project d z v) y :=
  contDiffAt_const.sub ((hn.inner ℝ contDiffAt_const).smul hn)

lemma wt_smooth {r : ℕ∞ω} (hn : ContDiffAt ℝ r d.normal y)
    (v : Fin i → E N) (J : Fin i → Fin N) : ContDiffAt ℝ r (wt d v J) y :=
  contDiffAt_prod (f := fun a z => project d z (v a) (J a)) fun a _ =>
    (EuclideanSpace.proj (𝕜 := ℝ) (J a)).contDiff.contDiffAt.comp y (pr_smooth hn _)

lemma frame_smooth (v : Fin i → E N) (hn : ContDiffAt ℝ (↑(i+j)) d.normal y)
    (hg : ContDiffAt ℝ (↑(i+j)) g y) :
    ContDiffAt ℝ (↑j) (fun z => frame d g i z v) y := by
  induction i generalizing j with
  | zero =>
    rw [zero_add] at hg
    exact hg
  | succ i ih =>
    simp only [frame_succ]
    have hn' : ContDiffAt ℝ (↑j) d.normal y := hn.of_le (by exact_mod_cast (by omega : j ≤ i+1+j))
    rw [show i+1+j = i+(j+1) by omega] at hn hg
    apply ContDiffAt.sum
    intro J _
    refine (wt_smooth hn' _ _).mul (ContDiffAt.clm_apply ?_ (pr_smooth hn' _))
    exact (ih _ hn hg).fderiv_right (by simp)

lemma frame_cov (v : Fin i → E N) (hn : ContDiffAt ℝ (↑i) d.normal y)
    (hg : ContDiffAt ℝ (↑i) g y) :
    cov d g i y v = frame d g i y v := by
  induction i generalizing y with
  | zero => rfl
  | succ i ih =>
    let u := fun a : Fin i => v a.succ
    let B := fun (J : Fin i → Fin N) z => frame d g i z (fun a => axis (J a))
    have he : (fun z => cov d g i z (fun a => project d y (u a))) =ᶠ[𝓝 y]
        fun z => ∑ J, wt d u J y * B J z := by
      filter_upwards [hn.eventually (by simp),hg.eventually (by simp)] with z h₁ h₂
      exact (ih _ (h₁.of_le (by simp)) (h₂.of_le (by simp))).trans
        (expand_proj d y (frame d g i z) u)
    have hd (J) : DifferentiableAt ℝ (B J) y :=
      (frame_smooth (j := 1) _ hn hg).differentiableAt (by simp)
    rw [cov,frame_succ,he.fderiv_eq,
      fderiv_fun_sum (A := fun J z => wt d u J y * B J z)
        (fun J _ => (hd J).const_mul _),sum_apply]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [fderiv_const_mul (hd J)]
    rfl

end Corner.NormalODE
