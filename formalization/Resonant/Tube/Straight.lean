module
public import Resonant.Tube.Fiber

@[expose] public noncomputable section
namespace Corner.Tube
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Outside
variable {N n : ℕ} {d : Data N} {x y z u e : E N} {r s t h a b : ℝ}
  {S D K : Set (E N)} {T : Collar d} {I : Set ℝ} {ξ η : E n} {A : E n →ₗ[ℝ] E N}
  {Φ : E n → E N} {v : Model n}

/-- First coordinate of the local inverse chart is the given signed distance. -/
lemma boundary_coordinates (hd : Geometry d) (hy : y ∈ d.surface) (T : Collar d) :
    ∃ (F : E N → Model (N-1)) (G : Model (N-1) → E N),
      ContDiffAt ℝ 1 F y ∧ F y = 0 ∧ (∀ x, (F x).fst = T.ρ x) ∧
      ContDiffAt ℝ 1 G 0 ∧ G 0 = y ∧
      (∀ᶠ x in 𝓝 y, G (F x) = x) ∧ ∀ᶠ z in 𝓝 0, F (G z) = z := by
  obtain ⟨R,he⟩ := Physical.align (identify hd.nontrivialDim) (normal_norm hd hy)
  let L := R.symm.toContinuousLinearEquiv
  let f := fun x => L (x-y)
  have h₀ : f y = 0 := by simp [f]
  have h₁ : HasFDerivAt f L.toContinuousLinearMap y := by
    have hk := L.hasFDerivAt.comp y ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const y)
    exact hk
  have h₂ : ContDiffAt ℝ 1 f y :=
    L.contDiff.contDiffAt.comp y (contDiffAt_id.sub contDiffAt_const)
  have hr := (T.reg_base hd hy).1
  have hm : HasFDerivAt T.ρ ((vertical (N-1)).comp L.toContinuousLinearMap) y := by
    convert (hr.differentiableAt one_ne_zero).hasFDerivAt using 1
    ext x
    rw [ContinuousLinearMap.comp_apply,vertical_apply,← inner_gradient_left,
      RefBuild.normal_distance hd (T := T) (T.near hd hy).self_of_nhds,(T.base hd hy).2,← he]
    change (R.symm x).fst = _
    rw [← axis_inner,← R.inner_map_map,R.apply_symm_apply]
  let Q (x) := f x + (T.ρ x - (vertical (N-1)) (f x)) • axis (N-1)
  have hf : ContDiffAt ℝ 1 Q y := h₂.add
    ((hr.sub ((vertical _).contDiff.contDiffAt.comp y h₂)).smul contDiffAt_const)
  have hq : HasFDerivAt Q L.toContinuousLinearMap y := by
    have h := h₁.add ((hm.sub ((vertical _).hasFDerivAt.comp y h₁)).smul_const (axis (N-1)))
    simp only [sub_self,ContinuousLinearMap.zero_smulRight,add_zero] at h
    exact h
  have hz : Q y = 0 := by simp [Q,h₀,(T.base hd hy).1]
  let G := hf.localInverse (f' := L) hq one_ne_zero
  have hg : ContDiffAt ℝ 1 G (Q y) := hf.to_localInverse hq one_ne_zero
  have hgy : G (Q y) = y := hf.localInverse_apply_image hq one_ne_zero
  have hstrict := hf.hasStrictFDerivAt hq one_ne_zero
  have hi : ∀ᶠ z in 𝓝 (Q y), Q (G z) = z := hstrict.eventually_right_inverse
  rw [hz] at hg hgy hi
  exact ⟨Q,G,hf,hz,fun x => by simp [Q],hg,hgy,hstrict.eventually_left_inverse,hi⟩


end Corner.Tube
