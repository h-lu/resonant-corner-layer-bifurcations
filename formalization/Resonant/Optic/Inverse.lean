module
public import Resonant.BandLeak.Integrated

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

def horizontalMap (R : Model (N-1) ≃ₗᵢ[ℝ] E N) :=
  (horizontal (N-1)).comp R.symm.toContinuousLinearEquiv.toContinuousLinearMap

lemma inverse_chart (hd : Geometry d) (hy : y ∈ d.surface) (T : Collar d)
    (he : R (axis (N-1)) = d.normal y) :
    ∃ Q : E N → Model (N-1), ∃ G : Model (N-1) → E N,
      Q y = 0 ∧ G 0 = y ∧ (∀ x, (Q x).fst = T.ρ x) ∧
      (∀ x, (Q x).snd = horizontalMap R (x-y)) ∧
      (∀ᶠ x in 𝓝 y, G (Q x) = x) ∧
      ∀ᶠ z in 𝓝 0, Q (G z) = z ∧ ContDiffAt ℝ ∞ G z := by
  let L := R.symm.toContinuousLinearEquiv
  let f := fun x => L (x-y)
  have h₀ : f y = 0 := by simp [f]
  have h₁ : HasFDerivAt f L.toContinuousLinearMap y := by
    have hk := L.hasFDerivAt.comp y ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const y)
    exact hk

  have hr := (T.reg_base hd hy).1
  have hm : HasFDerivAt T.ρ ((vertical (N-1)).comp L.toContinuousLinearMap) y := by
    convert (hr.differentiableAt one_ne_zero).hasFDerivAt using 1
    ext x
    rw [ContinuousLinearMap.comp_apply,vertical_apply,← inner_gradient_left,
      RefBuild.normal_distance hd (T := T) (T.near hd hy).self_of_nhds,(T.base hd hy).2,← he]
    change (R.symm x).fst = _
    rw [← axis_inner,← R.inner_map_map,R.apply_symm_apply]
  let Q (x) := f x + (T.ρ x - (vertical (N-1)) (f x)) • axis (N-1)
  have hq : HasFDerivAt Q L.toContinuousLinearMap y := by
    have h := h₁.add ((hm.sub ((vertical _).hasFDerivAt.comp y h₁)).smul_const (axis (N-1)))
    simp only [sub_self,ContinuousLinearMap.zero_smulRight,add_zero] at h
    exact h
  have hz : Q y = 0 := by simp [Q,h₀,(T.base hd hy).1]
  have hf : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ ∞ Q z := by
    filter_upwards [T.near hd hy] with z hz
    have ht : ContDiffAt ℝ ∞ f z :=
      L.contDiff.contDiffAt.comp z (contDiffAt_id.sub contDiffAt_const)
    exact ht.add (((T.local_info z hz).2.1.sub
      ((vertical _).contDiff.contDiffAt.comp z ht)).smul contDiffAt_const)
  have hi : (fderiv ℝ Q y).IsInvertible := ⟨L,hq.fderiv.symm⟩
  obtain ⟨G,hG,he⟩ := PathCalc.inverse hf hi
  have hgy := hG.self_of_nhds
  rw [hz] at hgy he
  exact ⟨Q,G,hz,hgy,fun x => by simp [Q],fun x => by simp [Q]; rw [← map_sub]; rfl,hG,he⟩

end Corner.Optic
