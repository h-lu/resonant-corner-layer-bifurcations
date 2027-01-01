module
public import Resonant.ChartDomain.Scale

@[expose] public noncomputable section
namespace Corner.ChartMeasure
open Set Filter Topology MeasureTheory JetPull OrthogonalTube
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {N : ℕ} {δ : Data N} {M : Cylinder} {ν : Normal} {U : Family N}
  {Γ : Set (E N)} {Y : ℝ → ℝ → E N} {p q : Slot} {a b c h r s t x y z ρ φ θ : ℝ}
  {W : ℝ → E N} {u v w : E N} {f : Revolution} {g : Placement}
variable {l : ℕ} {P₀ : Feet N l} {𝓜 : Fin l → Cylinder} {β : Field N} {j k : Fin l}
  {ι : Type} {R₀ : Away.Regime ι} {w₀ : ι → Slot} {n : ℕ} {S : Meridian.Scale}
open TubeChart
variable {ε η L c₀ : ℝ} {x₀ y₀ : E N} {X₀ : Slot → E N}
open Mixed Away
variable {Z₀ : Type} [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀]
  {F : E N → Z₀} {f : ι → E N → Z₀} {b₀ : Bool}
open ChartDomain
variable {δ₂ : Data 2} {δ₃ : Data 3} {Y₂ : ℝ → ℝ → E 2} {Y₃ : ℝ → ℝ → E 3}
  {β₂ : Field 2} {β₃ : Field 3} {L₂ : Slot → E 2} {L₃ : Slot → E 3}
  {s₂ : E 2} {s₃ : E 3} {G : Field N}


def two : E 2 →L[ℝ] Slot :=
  (EuclideanSpace.proj 0).prod ((EuclideanSpace.proj 1).prod 0)

def three : E 3 →L[ℝ] Slot :=
  (EuclideanSpace.proj 0).prod ((EuclideanSpace.proj 1).prod (EuclideanSpace.proj 2))

lemma two_apply (u : E 2) : two u = (u 0,u 1,0) := rfl
lemma three_apply (u : E 3) : three u = (u 0,u 1,u 2) := rfl

lemma columns (A : E N →ₗ[ℝ] E N) (e : OrthonormalBasis (Fin N) ℝ (E N)) (m : Fin N → ℝ)
    (he : ∀ j, A (EuclideanSpace.basisFun (Fin N) ℝ j) = m j • e j) :
    |LinearMap.det A| = |∏ j, m j| := by
  let B := EuclideanSpace.basisFun (Fin N) ℝ
  have hh : A ∘ B.toBasis = fun j => m j • e j := by
    rw [OrthonormalBasis.coe_toBasis]
    exact funext he
  have ht := B.toBasis.det_comp A B.toBasis
  rw [hh,B.toBasis.det_self,mul_one,AlternatingMap.map_smul_univ,smul_eq_mul] at ht
  rw [← ht,abs_mul,← Real.norm_eq_abs (B.toBasis.det e),B.det_to_matrix_orthonormalBasis,mul_one]

lemma plane_det (hd : DifferentiableAt ℝ L₂ (two s₂))
    (H : OrthogonalTube.Regular M L₂ (two s₂)) (ht : M.toroidal = false) :
    |LinearMap.det (fderiv ℝ (L₂ ∘ two) s₂).toLinearMap| =
      CylinderOp.jac M (two s₂).1 (two s₂).2.1 := by
  unfold OrthogonalTube.Regular at H
  rw [ht] at H
  obtain ⟨e,he⟩ := H.plane
  have ha := H.gp
  rw [fderiv_comp _ hd two.differentiableAt]
  rw [columns _ e ![1,rate M (two s₂)]]
  · simp [Fin.prod_univ_two,CylinderOp.jac,ht,rate]
    exact ha.le
  intro j
  fin_cases j <;> simp [he,OrthogonalTube.D,R,T,two]
  exact (smul_inv_smul₀ ha.ne' _).symm

lemma space_det (hd : DifferentiableAt ℝ L₃ (three s₃))
    (H : OrthogonalTube.Regular M L₃ (three s₃)) (ht : M.toroidal = true) :
    |LinearMap.det (fderiv ℝ (L₃ ∘ three) s₃).toLinearMap| =
      CylinderOp.jac M (three s₃).1 (three s₃).2.1 := by
  unfold OrthogonalTube.Regular at H
  rw [ht] at H
  obtain ⟨e,he⟩ := H.space
  have ha := H.gp
  have hb := H.bp
  rw [fderiv_comp _ hd three.differentiableAt]
  rw [columns _ e ![1,rate M (three s₃),radius M (three s₃)]]
  · simp [Fin.prod_univ_three,CylinderOp.jac,ht,rate,radius]
    exact congrArg₂ (· * ·) (abs_of_pos ha) (abs_of_pos hb)
  intro j
  fin_cases j <;> simp [he,OrthogonalTube.D,R,T,OrthogonalTube.P,three]
  · exact (smul_inv_smul₀ ha.ne' _).symm
  · exact (smul_inv_smul₀ hb.ne' _).symm


end Corner.ChartMeasure
