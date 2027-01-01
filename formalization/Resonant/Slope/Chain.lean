module
public import Resonant.GrowthJets.Mode

@[expose] public noncomputable section
namespace Corner.Slope
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Up Flatten
variable {N : ℕ} {d e : Data N} {x y z a n : E N} {u w f g p q : Field N}
  {i j k : ℕ} {ρ r s t C K ε : ℝ}
open RefBuild Mobile
variable {Φ Ψ : E N → E N} {B : ℕ → Data N} {P Q : ℕ → E N → E N} {X Y : ℕ → E N}
open Outside Locality Away
variable {b c : ℝ} {S : Set (Data N)}

variable {F : E N → E N}

lemma chain (hF : ContDiffAt ℝ 2 F x) (hf : ContDiffAt ℝ 2 f (F x)) (w v : E N) :
    Hess (f ∘ F) x w v = Hess f (F x) (fderiv ℝ F x w) (fderiv ℝ F x v) +
      fderiv ℝ f (F x) (fderiv ℝ (fderiv ℝ F) x w v) := by
  have he : D (f ∘ F) v =ᶠ[𝓝 x] fun y => fderiv ℝ f (F y) (fderiv ℝ F y v) := by
    filter_upwards [hF.eventually (by decide),hF.continuousAt.eventually
      (hf.eventually (by decide))] with y hy hz
    rw [D,fderiv_comp y (hz.differentiableAt (by decide)) (hy.differentiableAt (by decide))]
    rfl
  have h₁ := ((hf.fderiv_right (by decide : (1:ℕ∞ω)+1 ≤ 2)).differentiableAt
    (by decide)).hasFDerivAt.comp x (hF.differentiableAt (by decide)).hasFDerivAt
  have h₂ := ((hF.fderiv_right (by decide : (1:ℕ∞ω)+1 ≤ 2)).differentiableAt
    (by decide)).hasFDerivAt.clm_apply (hasFDerivAt_const v x)
  rw [← D_deriv (hf.comp x hF),he.fderiv_eq]
  change fderiv ℝ (fun y => (fderiv ℝ f ∘ F) y (fderiv ℝ F y v)) x w = _
  rw [(h₁.clm_apply h₂).fderiv]
  simp [Hess,add_comm]

lemma second (hF : ContDiffAt ℝ ∞ F x) (hf : ContDiffAt ℝ ∞ f (F x))
    (h₁ : ‖fderiv ℝ F x‖ ≤ K) (h₂ : ‖iteratedFDeriv ℝ 2 F x‖ ≤ K)
    (hb : ‖fderiv ℝ f (F x)‖ ≤ b) (hb' : ‖iteratedFDeriv ℝ 2 f (F x)‖ ≤ b) :
    ‖iteratedFDeriv ℝ 2 (f ∘ F) x‖ ≤ b * (K^2+K) := by
  have hK := (norm_nonneg _).trans h₁
  have h₀ := (norm_nonneg _).trans hb
  rw [← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_one] at h₂ hb' ⊢
  apply ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity)
  intro w v
  change ‖Hess (f ∘ F) x w v‖ ≤ _
  rw [chain (hF.of_le (by simp)) (hf.of_le (by simp))]
  have ha := (fderiv ℝ F x).le_of_opNorm_le h₁
  refine (norm_add_le ..).trans (le_trans (add_le_add
    ((Hess f (F x)).le_opNorm₂ _ _) ((fderiv ℝ f (F x)).le_of_opNorm_le hb _)) ?_)
  unfold Hess
  calc
    _ ≤ b*(K*‖w‖)*(K*‖v‖) + b*(K*‖w‖*‖v‖) := by
      have he := ((fderiv ℝ (fderiv ℝ F) x).le_opNorm₂ w v).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ (norm_nonneg w)) (norm_nonneg v))
      gcongr
      · exact ha _
      · exact ha _
    _ = _ := by ring

end Corner.Slope
