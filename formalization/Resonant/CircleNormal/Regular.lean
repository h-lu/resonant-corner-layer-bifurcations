module
public import Resonant.CircleNormal.Family

@[expose] public noncomputable section
namespace Corner.CircleNormal
open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
open MovingJet RadialJet BlockSpeed
variable {k n m j l : ℕ} {x y u w : E k} {Φ Ψ : E k → ℝ} {F G Q : E k → E k}
    {a b c d s t r A B C H ε δ η ρ p : ℝ} {J K : E k →L[ℝ] E k} {tor : Bool}
variable {θ φ ρ₀ ν : E 1} {z w₀ : E 2} {R : ℝ}
open CircleFrame PhaseFiber PhaseAtlas RootAnnulus
variable {v u₀ : E 1} {W₀ F₀ G₀ : E 2 → E 2} {Φ₀ : E 2 → ℝ} {γ : E 1 → E 1}

lemma derivative (R : ℝ) (θ v : E 1) (p : E 1 × E 1) :
    fderiv ℝ (Function.uncurry (circle R).point) (θ,v) p =
    line p.2 • dir θ + ((R + line v) * line p.1) • perp θ := by
  have h₁ := (line.toContinuousLinearMap.hasFDerivAt.comp (θ,v)
    (hasFDerivAt_snd (𝕜 := ℝ))).const_add R
  have h₂ := ((CircleFrame.smooth.differentiable (by simp) θ).hasFDerivAt.comp (θ,v)
    (hasFDerivAt_fst (𝕜 := ℝ)))
  have he : Function.uncurry (circle R).point =
      fun p : E 1 × E 1 => (R+line p.2) • dir p.1 := funext fun p => formula _ _ _
  rw [he]
  erw [(h₁.smul h₂).fderiv]
  change (R + line v) • (fderiv ℝ dir θ p.1) + line p.2 • dir θ = _
  rw [tangent,smul_smul,add_comm]

lemma bij (θ : E 1) (hv : ‖v‖ < R) :
    Function.Bijective (fderiv ℝ (Function.uncurry (circle R).point) (θ,v)) := by
  let L := fderiv ℝ (Function.uncurry (circle R).point) (θ,v)
  have h : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    unfold L at hp
    rw [derivative] at hp
    obtain ⟨h₁,h₂⟩ := separation θ hp
    have h₃ := (mul_eq_zero.mp h₂).resolve_left (positive_offset hv).ne'
    exact Prod.ext (line.injective (h₃.trans (map_zero line).symm))
      (line.injective (h₁.trans (map_zero line).symm))
  exact ⟨h,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := L.toLinearMap) (by simp [E,Module.finrank_prod])).mp h⟩

lemma away (hz : ‖z‖ < R/2) (θ : E 1) (hv : ‖v‖ < R/2) : (circle R).point θ v ≠ z := by
  have hR : 0 < R := by linarith [norm_nonneg v]
  intro he
  have ht := norm_le_norm_sub_add ((circle R).center θ) z
  rw [size hR,← dist_eq_norm,dist_comm,← he,(circle R).dist] at ht
  rw [he] at ht
  linarith

lemma cover (hz : |‖z‖-R| < d) :
    ∃ θ v, Fundamental θ ∧ ‖v‖ < d ∧ (circle R).point θ v = z := by
  obtain ⟨θ,ht,he⟩ := every z
  refine ⟨θ,line.symm (‖z‖-R),ht,?_,?_⟩
  · rwa [length,line.apply_symm_apply]
  · rw [formula,line.apply_symm_apply,add_sub_cancel,he]

end Corner.CircleNormal
