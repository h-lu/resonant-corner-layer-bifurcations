module
public import Resonant.Optic.Lift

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

def density (Φ : E (N-1) → E N) (u : E (N-1)) :=
  (fderiv ℝ Φ u).toLinearMap.normDet

structure Regular (Z : Base B ρ x₀) (ξ : E (N-1)) : Prop where
  smooth : ContDiffAt ℝ ∞ Z.Φ ξ
  mem : Z.Φ ξ ∈ B.D
  right : coord Z.U x₀ (Z.Φ ξ) = ξ
  inv : ∀ v, Z.U (fderiv ℝ Z.Φ ξ v) = v
  tangent : ∀ v, ⟪B.d.normal (Z.Φ ξ), fderiv ℝ Z.Φ ξ v⟫ = 0

lemma Base.regular (Z : Base B ρ x₀) : ∀ᶠ ξ in 𝓝 0, Regular Z ξ := by
  filter_upwards [eventually_eventually_nhds.mpr Z.near] with ξ h
  obtain ⟨hs,hm,hi⟩ := h.self_of_nhds
  have hd := hs.differentiableAt (by simp)
  have ht : Tube.OnSurface B.d Z.Φ ξ := ⟨hd,h.mono fun _ hu => B.label.1 hu.2.1⟩
  refine ⟨hs,hm,hi,?_,ht.tangent B.hd⟩
  have he : coord Z.U x₀ ∘ Z.Φ =ᶠ[𝓝 ξ] id := h.mono fun _ hu => hu.2.2
  have ha := ((coord_deriv Z.U x₀ (Z.Φ ξ)).comp ξ hd.hasFDerivAt).congr_of_eventuallyEq he.symm
  intro v
  exact DFunLike.congr_fun (ha.unique (hasFDerivAt_id (𝕜 := ℝ) ξ)) v

lemma Regular.pos (h : Regular Z ξ₀) : 0 < density Z.Φ ξ₀ := by
  have hi : Function.Injective (fderiv ℝ Z.Φ ξ₀) := Function.LeftInverse.injective h.inv
  exact lt_of_le_of_ne (LinearMap.normDet_nonneg _) (fun he =>
    LinearMap.normDet_eq_zero_iff_ker_ne_bot.mp he.symm (LinearMap.ker_eq_bot.mpr hi))

lemma gram (A : E m →L[ℝ] E N) :
    A.toLinearMap.normDet^2 = (A.adjoint.comp A).det := A.normDet_sq

lemma Regular.density_reg (h : Regular Z ξ₀) : ContDiffAt ℝ ∞ (density Z.Φ) ξ₀ := by
  have ha := h.smooth.fderiv_right (m := ∞) (by simp)
  have hg : ContDiffAt ℝ ∞ (fun z => density Z.Φ z ^ 2) ξ₀ := by
    simp only [density,gram]
    exact (SurfacePDE.det_smooth _).contDiffAt.comp ξ₀
      (((ContinuousLinearMap.adjoint :
        (E (N-1) →L[ℝ] E N) ≃ₗᵢ[ℝ] (E N →L[ℝ] E (N-1))).contDiff.contDiffAt.comp ξ₀ ha).clm_comp ha)
  simpa only [Real.sqrt_sq (LinearMap.normDet_nonneg _),density] using!
    hg.sqrt (pow_ne_zero 2 h.pos.ne')

lemma Regular.pair (h : Regular Z ξ₀) (p v : E (N-1)) :
    ⟪lift Z.U B.d (Z.Φ ξ₀) p, fderiv ℝ Z.Φ ξ₀ v⟫ = ⟪p,v⟫ := by
  rw [lift_pair,Corner.project,h.tangent,zero_smul,sub_zero,h.inv]

lemma horizontal_pair (R : Model (N-1) ≃ₗᵢ[ℝ] E N) (hx : ⟪R (axis (N-1)),x⟫ = 0)
    (y : E N) : ⟪horizontalMap R x,horizontalMap R y⟫ = ⟪x,y⟫ := by
  rw [← R.symm.inner_map_map, R.symm_apply_apply,axis_inner] at hx
  rw [← R.symm.inner_map_map x y,WithLp.prod_inner_apply]
  change _ = ⟪(R.symm x).fst,(R.symm y).fst⟫ + ⟪(R.symm x).snd,(R.symm y).snd⟫
  rw [hx,inner_zero_left,zero_add]
  rfl

end Corner.Optic
