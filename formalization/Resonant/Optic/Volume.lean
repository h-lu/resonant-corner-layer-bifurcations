module
public import Resonant.Optic.Jacobian

@[expose] public noncomputable section
namespace Corner.Optic
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 470000
open Physical Outside
open SliceForm (tang tang_inner symmetry perp)
open Virial (divergence)
open Compression (window short)
variable {N n : ℕ} {d : Data N} {x y z e w : E N} {D : Set (E N)} {T : Collar d}
  {f g u p q V : Field N} {X Y : E N → E N} {χ η : Line} {v : Normal} {W : Coeff N}
  {r t a b c h C ε δ : ℝ} {i j m : ℕ}
open Surface (C2 Sheet grad energy form op)
variable {B : Sheet N} {ρ : Field N} {ξ ζ : B.space} {l ℓ : ℝ}
open SurfaceSpec (DataSet bounded)
open SurfaceSpec (μ)
variable {s : DataSet B 1 0 ρ}
  {R : Model (N-1) ≃ₗᵢ[ℝ] E N} {p₀ q₀ ξ₀ : E (N-1)} {x₀ : E N}
  {Φ : E (N-1) → E N} {Ψ : E N → E (N-1)} {U : E N →L[ℝ] E (N-1)}
open RefBuild (coord_zero)
variable {Z : Base B ρ x₀}

lemma normDet_adjoint (L : E m →L[ℝ] E m) :
    L.adjoint.toLinearMap.normDet = L.toLinearMap.normDet := by
  apply (sq_eq_sq₀ (LinearMap.normDet_nonneg _) (LinearMap.normDet_nonneg _)).mp
  rw [gram,gram,ContinuousLinearMap.adjoint_adjoint]
  change LinearMap.det (L.toLinearMap.comp L.adjoint.toLinearMap) =
    LinearMap.det (L.adjoint.toLinearMap.comp L.toLinearMap)
  rw [LinearMap.det_comp,LinearMap.det_comp,mul_comm]

lemma Regular.linear (h : Regular Z ξ₀) :
    ∃ L : E (N-1) →L[ℝ] E (N-1), L.toLinearMap.normDet = density Z.Φ ξ₀ ∧
      ∀ p, ∃ v, L v = p ∧ ‖lift Z.U B.d (Z.Φ ξ₀) p‖ = ‖v‖ := by
  let y := Z.Φ ξ₀
  have hy := B.label.1 h.mem
  obtain ⟨R,he⟩ := Physical.align (identify B.hd.nontrivialDim) (normal_norm B.hd hy)
  let A := fderiv ℝ Z.Φ ξ₀
  let M := (horizontalMap R).comp A
  have hM : M.adjoint.comp M = A.adjoint.comp A := by
    apply ContinuousLinearMap.ext
    intro u
    apply ext_inner_right ℝ
    intro v
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_left]
    exact horizontal_pair R (by rw [he]; exact h.tangent u) (A v)
  refine ⟨M.adjoint,?_,?_⟩
  · rw [normDet_adjoint]
    apply (sq_eq_sq₀ (LinearMap.normDet_nonneg _) (LinearMap.normDet_nonneg _)).mp
    rw [gram,gram,hM]
  intro p
  let w := lift Z.U B.d y p
  have hw : ⟪R (axis (N-1)),w⟫ = 0 := by
    rw [he]
    exact perp B.hd hy _
  refine ⟨horizontalMap R w,?_,?_⟩
  · apply ext_inner_right ℝ
    intro v
    rw [ContinuousLinearMap.adjoint_inner_left]
    change ⟪horizontalMap R w,horizontalMap R (A v)⟫ = _
    rw [horizontal_pair R hw]
    exact h.pair p v
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,horizontal_pair R hw]

lemma Regular.ellipsoid (h : Regular Z ξ₀) (s : DataSet B 1 0 ρ) :
    volume.real {p | Z.freq (ξ₀,p) ≤ 1} = density Z.Φ ξ₀ *
      (omega (N-1) * ρ (Z.Φ ξ₀) ^ (((N-1:ℕ):ℝ)/2)) := by
  obtain ⟨L,hL,hv⟩ := h.linear
  have hi : Function.Injective L :=
    (LinearMap.injective_iff_surjective (f := L.toLinearMap)).mpr fun p =>
      (hv p).imp fun _ ht => ht.1
  let a := ρ (Z.Φ ξ₀)
  have ha : 0 < a := s.weight _ h.mem
  have he : {p | Z.freq (ξ₀,p) ≤ 1} = L '' closedBall 0 (Real.sqrt a) := by
    ext p
    obtain ⟨v,rfl,hw⟩ := hv p
    change ‖lift Z.U B.d (Z.Φ ξ₀) (L v)‖^2 / a ≤ 1 ↔ _
    rw [hw,div_le_iff₀ ha,one_mul,hi.mem_set_image,Metric.mem_closedBall,dist_zero_right]
    exact (Real.le_sqrt (norm_nonneg _) ha.le).symm
  have hx : Real.sqrt a ^ (N-1) = a ^ (((N-1:ℕ):ℝ)/2) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast ha.le]
    congr 1
    ring
  rw [he,Measure.real,Measure.addHaar_image_continuousLinearMap,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _),← LinearMap.normDet_eq_abs_det,hL,
    ← Measure.real,Measure.addHaar_real_closedBall _ _ (Real.sqrt_nonneg _)]
  simp only [E,finrank_euclideanSpace_fin,hx,omega,mul_comm _ (volume.real _)]
  rfl

end Corner.Optic
