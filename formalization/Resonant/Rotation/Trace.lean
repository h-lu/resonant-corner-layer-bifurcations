module
public import Resonant.Rotation.Labels

@[expose] public noncomputable section
namespace Corner.Rotation
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open PairAxes (Axes standard)
variable {k j n m : ℕ} {x y z : E (k+1+j)} {a b c : E (k+1)} {e w : E (j+1)}
  {p q : Field (k+1)} {d : Data (k+1)} {D : Set (E (k+1))}
  {r s t h R : ℝ} {v : Normal}

lemma grad_diff {u : Field n} {z : E n} (hu : ContDiffAt ℝ 2 u z) :
    DifferentiableAt ℝ (gradient u) z :=
  (Physical.smooth_grad (k := 1) hu).differentiableAt (by decide)

lemma lap_trace {u : Field n} {z : E n} (hu : ContDiffAt ℝ 2 u z) :
    Lap u z = LinearMap.trace ℝ (E n) (fderiv ℝ (gradient u) z).toLinearMap := by
  rw [UC.lap hu,LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin n) ℝ).toBasis,
    Matrix.trace]
  apply Finset.sum_congr rfl
  intro i _
  have he : UC.D i u = (EuclideanSpace.proj i : E n →L[ℝ] ℝ) ∘ gradient u :=
    funext (Physical.d_eq i u)
  rw [he,UC.D,fderiv_comp _ (ContinuousLinearMap.differentiableAt _) (grad_diff hu),ContinuousLinearMap.fderiv]
  simp [LinearMap.toMatrix_apply,UC.basis]

lemma proj_ray (hx : 0 < tau (quotient (k+1) j x)) (a : E (k+1)) :
    fderiv ℝ (quotient (k+1) j) x (ray (dir (k := k) (j := j) x) a) = a := by
  apply ext
  · rw [proj_fst hx,ray_fst]
  rw [proj_tau hx,ray_snd,real_inner_smul_right,real_inner_self_eq_norm_sq,dir_norm hx,one_pow,mul_one]

lemma trace {P : E n →L[ℝ] E m} {L : E m →L[ℝ] E n} (h : ∀ a, P (L a) = a)
    (F : E m →L[ℝ] E m) (t : ℝ) :
    LinearMap.trace ℝ (E n)
      (L.comp (F.comp P) + t • (ContinuousLinearMap.id ℝ (E n) - L.comp P)).toLinearMap =
      LinearMap.trace ℝ (E m) F.toLinearMap + t*((n:ℝ)-m) := by
  have he : P.toLinearMap.comp L.toLinearMap = LinearMap.id := LinearMap.ext h
  change LinearMap.trace ℝ (E n) (L.toLinearMap.comp (F.toLinearMap.comp P.toLinearMap) +
    t • (LinearMap.id - L.toLinearMap.comp P.toLinearMap)) = _
  rw [map_add,map_smul,map_sub,LinearMap.trace_comp_comm',LinearMap.trace_comp_comm' P.toLinearMap,
    LinearMap.comp_assoc,he,LinearMap.comp_id,LinearMap.trace_id,LinearMap.trace_id]
  simp

end Corner.Rotation
