module
public import Resonant.Flatten.Chart
public import TauCeti.Analysis.Calculus.Bilinear

/-! The two coefficients of the weak equation in local coordinates.
The determinant belongs to both of them. -/
@[expose] public noncomputable section
namespace Corner.Flatten
open MeasureTheory Set Filter Topology Metric TopologicalSpace TauCeti Elliptic
open scoped RealInnerProductSpace ContDiff NNReal Distributions
set_option autoImplicit false
variable {N : ℕ} {e x y v : E N} {r : ℝ}
variable {s : ℝ} {V f : Field N} {Ω : Set (E N)} {F Φ : E N → E N}

abbrev Endo (N : ℕ) := E N →L[ℝ] E N

def metric (L : Endo N) : Form N := (euclid N).bilinearComp L.adjoint L.adjoint
def tensor (F Φ : E N → E N) (x : E N) := jac Φ x • metric (fderiv ℝ F (Φ x))
def mass (Φ : E N → E N) (V : Field N) (x) := jac Φ x * V (Φ x)

lemma tensor_apply (F Φ : E N → E N) (x v w) :
    tensor F Φ x v w =
    jac Φ x * ⟪(fderiv ℝ F (Φ x)).adjoint v,(fderiv ℝ F (Φ x)).adjoint w⟫ := rfl

lemma tensor_symm (F Φ : E N → E N) (x v w) : tensor F Φ x v w = tensor F Φ x w v :=
  by rw [tensor_apply,tensor_apply,real_inner_comm]

lemma det_smooth (N : ℕ) : ContDiff ℝ 2 (fun L : Endo N => L.det) := by
  let b := (EuclideanSpace.basisFun (Fin N) ℝ).toBasis
  change ContDiff ℝ 2 (fun L : Endo N => LinearMap.det (L : E N →ₗ[ℝ] E N))
  simp_rw [← LinearMap.det_toMatrix b,Matrix.det_apply']
  apply ContDiff.sum
  intro σ _
  apply contDiff_const.mul
  apply contDiff_prod
  intro i _
  rw [show (fun L : Endo N => LinearMap.toMatrix b b (L : E N →ₗ[ℝ] E N) (σ i) i) =
      fun L => (b.coord (σ i)).toContinuousLinearMap (L (b i)) from
    funext fun L => by rw [LinearMap.toMatrix_apply]; rfl]
  exact (b.coord (σ i)).toContinuousLinearMap.contDiff.comp
    (contDiff_id.clm_apply (contDiff_const (c := b i)))

lemma metric_smooth (N : ℕ) : ContDiff ℝ 2 (@metric N) := by
  have ha : ContDiff ℝ 2 (fun L : Endo N => L.adjoint) :=
    (ContinuousLinearMap.adjoint : Endo N ≃ₗᵢ[ℝ] Endo N).contDiff
  rw [← contDiffOn_univ]
  exact (contDiffOn_const (c := euclid N)).clm_bilinearComp ha.contDiffOn ha.contDiffOn

lemma jac_smooth (h : ContDiffAt ℝ 3 Φ x) (hp : 0 < jac Φ x) :
    ContDiffAt ℝ 2 (jac Φ) x :=
  (((det_smooth N).contDiffAt).comp x (h.fderiv_right
    (by decide : (2:ℕ∞ω)+1 ≤ 3))).abs (n := 2) (abs_pos.mp hp)

lemma tensor_smooth (h : ContDiffAt ℝ 3 Φ x) (hF : ContDiffAt ℝ 3 F (Φ x))
    (hp : 0 < jac Φ x) : ContDiffAt ℝ 2 (tensor F Φ) x := by
  let : IsBoundedSMul ℝ (Form N) := NormedSpace.toIsBoundedSMul (𝕜 := ℝ) (E := Form N)
  exact (jac_smooth h hp).smul ((metric_smooth N).contDiffAt.comp x
    ((hF.fderiv_right (by decide : (2:ℕ∞ω)+1 ≤ 3)).comp x (h.of_le (by decide))))

lemma mass_smooth (h : ContDiffAt ℝ 3 Φ x) (hV : ContDiffAt ℝ 1 V (Φ x))
    (hp : 0 < jac Φ x) : ContDiffAt ℝ 1 (mass Φ V) x :=
  ((jac_smooth h hp).of_le (by decide)).mul (hV.comp x (h.of_le (by decide)))

lemma jac_id (h : HasFDerivAt Φ (ContinuousLinearMap.id ℝ _) x) : jac Φ x = 1 := by
  rw [jac,h.fderiv]
  change |LinearMap.det (LinearMap.id : E N →ₗ[ℝ] E N)| = 1
  simp

lemma tensor_id (h : HasFDerivAt Φ (ContinuousLinearMap.id ℝ _) x)
    (hF : HasFDerivAt F (ContinuousLinearMap.id ℝ _) (Φ x)) :
    tensor F Φ x = euclid N := by
  ext v w
  rw [tensor_apply,jac_id h,one_mul,hF.fderiv,ContinuousLinearMap.adjoint_id]
  rfl

end Corner.Flatten
