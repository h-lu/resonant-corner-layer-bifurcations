module
public import Resonant.Physical.Space
public import Resonant.Continuation.Calculus

/-! Calculus at the physical boundary, including all integrability statements
used in Green's formula. -/
public noncomputable section
namespace Corner.Physical
open MeasureTheory Filter Set Topology Metric TopologicalSpace TauCeti
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false
variable {N : ℕ} {d : Data N} {u v : Field N} {x : E N}

lemma smooth_grad {k : ℕ∞ω} (hu : ContDiffAt ℝ (k+1) u x) :
    ContDiffAt ℝ k (gradient u) x :=
  (InnerProductSpace.toDual ℝ (E N)).symm.contDiff.contDiffAt.comp _
    (hu.fderiv_right le_rfl)

lemma grad_cont (hu : ∀ x ∈ d.closed, ContDiffAt ℝ 1 u x) :
    ContinuousOn (gradient u) d.closed :=
  (InnerProductSpace.toDual ℝ (E N)).symm.continuous.comp_continuousOn
    (fun x hx => ((hu x hx).continuousAt_fderiv (by decide)).continuousWithinAt)

lemma d_smooth (i : Fin N) (hu : ContDiffAt ℝ 2 u x) :
    ContDiffAt ℝ 1 (UC.D i u) x :=
  (hu.fderiv_right (by decide : (1:ℕ∞ω) + 1 ≤ 2)).clm_apply contDiffAt_const

lemma lap_contAt (hu : ContDiffAt ℝ 2 u x) : ContinuousAt (Lap u) x := by
  have h : ContinuousAt (fun z => ∑ i, UC.D i (UC.D i u) z) x :=
    tendsto_finsetSum _ (fun i _ =>
      ((d_smooth i hu).continuousAt_fderiv (by decide)).clm_apply continuousAt_const)
  exact h.congr (by
    filter_upwards [hu.eventually (by decide)] with y hy
    exact (UC.lap hy).symm)

lemma lap_cont (hu : ∀ x ∈ d.closed, ContDiffAt ℝ 2 u x) :
    ContinuousOn (Lap u) d.closed := fun x hx => (lap_contAt (hu x hx)).continuousWithinAt

lemma inner_eq (x y : E N) : ⟪x,y⟫ = ∑ i, x i * y i := by
  simp [PiLp.inner_apply,mul_comm]

lemma mem_partial {v : E N → E N} (hv : MemLp v 2 (volume.restrict d.Ω)) (i : Fin N) :
    MemLp (fun x => v x i) 2 (volume.restrict d.Ω) :=
  hv.continuousLinearMap_comp (EuclideanSpace.proj i : E N →L[ℝ] ℝ)

lemma int_inner {u v : E N → E N} (hu : MemLp u 2 (volume.restrict d.Ω))
    (hv : MemLp v 2 (volume.restrict d.Ω)) :
    Integrable (fun x => ⟪u x,v x⟫) (volume.restrict d.Ω) := by
  simp_rw [inner_eq]
  exact integrable_finsetSum _ (fun i _ => (mem_partial hu i).integrable_mul (mem_partial hv i))

lemma int_green (hd : Geometry d) (hu : ∀ x ∈ d.closed, ContDiffAt ℝ 2 u x)
    {f : PhysicalJet N} (hf : SobolevOne d f) :
    Integrable (fun x => Lap u x * f.val x + ⟪gradient u x,f.grad x⟫) (volume.restrict d.Ω) :=
  ((mem_of_continuous hd (lap_cont hu)).integrable_mul hf.1).add
    (int_inner (mem_of_continuous hd (grad_cont fun x hx => (hu x hx).of_le (by decide))) hf.2.1)

lemma d_eq (i : Fin N) (u : Field N) (x : E N) : UC.D i u x = gradient u x i :=
  fderiv_standard u x i

lemma sum_rule (hv : DifferentiableAt ℝ v x) (hu : ContDiffAt ℝ 2 u x) (f : PhysicalJet N) :
    (∑ i, (UC.D i (fun z => v z * UC.D i u z) x * f.val x +
      v x * UC.D i u x * f.grad x i)) =
      v x * (Lap u x * f.val x + ⟪gradient u x,f.grad x⟫) +
      fderiv ℝ v x (gradient u x) * f.val x := by
  have he (i : Fin N) := UC.d_mul i hv ((d_smooth i hu).differentiableAt (by decide))
  simp_rw [he,UC.lap hu,← inner_gradient_left,inner_eq,mul_add]
  simp only [Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [d_eq i u,d_eq i v]
  ring

end Corner.Physical
