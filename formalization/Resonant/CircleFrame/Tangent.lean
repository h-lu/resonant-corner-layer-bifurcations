module
public import Resonant.CircleFrame.Direction

@[expose] public noncomputable section
namespace Corner.CircleFrame
open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
open MovingJet RadialJet BlockSpeed
variable {k n m j l : ℕ} {x y u w : E k} {Φ Ψ : E k → ℝ} {F G Q : E k → E k}
    {a b c d s t r A B C H ε δ η ρ p : ℝ} {J K : E k →L[ℝ] E k} {tor : Bool}
variable {θ φ ρ₀ ν : E 1} {z w₀ : E 2} {R : ℝ}

lemma smooth : ContDiff ℝ ∞ dir :=
  plane.contDiff.comp (Orbit.phase_smooth.comp line.contDiff)

lemma phase_d (t : ℝ) : HasDerivAt phase (Complex.I * phase t) t := by
  simpa using Orbit.phase_deriv 1 t

lemma tangent (θ v : E 1) : fderiv ℝ dir θ v = line v • perp θ := by
  have ht := (phase_d (line θ)).hasFDerivAt.comp θ line.toContinuousLinearMap.hasFDerivAt
  have h := plane.toContinuousLinearMap.hasFDerivAt.comp θ ht
  rw [show fderiv ℝ dir θ = _ from h.fderiv,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply]
  exact map_smul plane (line v) (Complex.I * phase (line θ))

def normal (θ : E 1) : E 1 →L[ℝ] E 2 := line.toContinuousLinearMap.smulRight (dir θ)

lemma normal_apply (θ v : E 1) : normal θ v = line v • dir θ := rfl

lemma isometry (θ v : E 1) : ‖normal θ v‖ = ‖v‖ := by
  rw [normal_apply,norm_smul,norm_dir,mul_one,line.norm_map]

lemma separation (θ : E 1) {a b : ℝ} (h : a • dir θ + b • perp θ = 0) :
    a = 0 ∧ b = 0 := by
  have h₁ := congrArg (fun x => ⟪x,dir θ⟫) h
  have h₂ := congrArg (fun x => ⟪x,perp θ⟫) h
  have he : ⟪dir θ,perp θ⟫ = 0 := by rw [real_inner_comm,orthogonal]
  simp only [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,norm_dir,
    norm_perp,orthogonal,he,one_pow,mul_one,mul_zero,add_zero,zero_add,
    inner_zero_left] at h₁ h₂
  exact ⟨h₁,h₂⟩

lemma distinct (h : Fundamental θ) (h' : Fundamental φ) (ha : 0 < a) (hb : 0 < b)
    (he : a • dir θ = b • dir φ) : θ = φ ∧ a = b := by
  have hf := congrArg norm he
  rw [norm_smul,norm_dir,norm_smul,norm_dir,mul_one,mul_one,Real.norm_of_nonneg ha.le,
    Real.norm_of_nonneg hb.le] at hf
  subst b
  exact ⟨one h h' (smul_right_injective _ ha.ne' he),rfl⟩

end Corner.CircleFrame
