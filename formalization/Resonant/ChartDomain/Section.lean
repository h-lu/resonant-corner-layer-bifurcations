module
public import Resonant.ChartDomain.Fit

@[expose] public noncomputable section
namespace Corner.ChartDomain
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


def right (M : Cylinder) (X : Slot → E N) (p : Slot) : E N →L[ℝ] Slot :=
  (innerSL ℝ (D R X p)).prod
    (((rate M p ^ 2)⁻¹ • innerSL ℝ (D T X p)).prod
      ((radius M p ^ 2)⁻¹ • innerSL ℝ (D OrthogonalTube.P X p)))

lemma right_apply (M : Cylinder) (X : Slot → E N) (p : Slot) (u : E N) :
    right M X p u = ⟪D R X p,u⟫ • R + (⟪D T X p,u⟫ / (rate M p)^2) • T +
      (⟪D OrthogonalTube.P X p,u⟫ / (radius M p)^2) • OrthogonalTube.P := by
  ext <;> simp [right,R,T,OrthogonalTube.P,div_eq_mul_inv,mul_comm]

lemma right_inverse (H : OrthogonalTube.Regular M X₀ p) (u : E N) :
    fderiv ℝ X₀ p (right M X₀ p u) = u := by
  rw [right_apply,map_add,map_add,map_smul,map_smul,map_smul]
  exact Ortho.resolve H u

lemma local_right {F : Slot → E N} (hf : ContDiffAt ℝ ∞ F p)
    (hf' : OrthogonalTube.Regular M F p) :
    ∃ G : E N → Slot, G (F p) = p ∧ ContDiffAt ℝ ∞ G (F p) ∧ F ∘ G =ᶠ[𝓝 (F p)] id := by
  let L := right M F p
  let X : E N → Slot := fun y => p + L (y - F p)
  have hx : X (F p) = p := by simp [X]
  have hs : ContDiff ℝ ∞ X :=
    contDiff_const.add (L.contDiff.comp (contDiff_id.sub contDiff_const))
  have h₀ : HasFDerivAt X L (F p) := by
    simpa [X] using
      (L.hasFDerivAt.comp (F p) ((hasFDerivAt_id _).sub_const (F p))).const_add p
  let G := F ∘ X
  let I := ContinuousLinearEquiv.refl ℝ (E N)
  have hG : G (F p) = F p := congrArg F hx
  have hF : ContDiffAt ℝ ∞ F (X (F p)) := hx.symm ▸ hf
  have h₁ : ContDiffAt ℝ ∞ G (F p) := hF.comp _ hs.contDiffAt
  have hd : HasFDerivAt G (I : E N →L[ℝ] E N) (F p) := by
    have he := (hF.differentiableAt (by simp)).hasFDerivAt.comp _ h₀
    have hh : (fderiv ℝ F (X (F p))).comp L = (I : E N →L[ℝ] E N) := by
      rw [hx]
      ext u : 1
      exact right_inverse hf' u
    rwa [hh] at he
  have hne : (∞:ℕ∞ω) ≠ 0 := by simp
  let J := h₁.localInverse hd hne
  have hJ : J (G (F p)) = F p := h₁.localInverse_apply_image hd hne
  have hsJ : ContDiffAt ℝ ∞ J (G (F p)) := h₁.to_localInverse hd hne
  have he : G ∘ J =ᶠ[𝓝 (G (F p))] id :=
    (h₁.hasStrictFDerivAt hd hne).eventually_right_inverse
  rw [hG] at hJ hsJ he
  exact ⟨X ∘ J,(congrArg X hJ).trans hx,hs.contDiffAt.comp _ hsJ,he⟩


end Corner.ChartDomain
