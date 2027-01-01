module
public import Resonant.Harmonic.Basic

@[expose] public noncomputable section
namespace Corner.Harmonic
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {N l k n : ℕ} {v : Normal} {d e : Data N} {x y z : E N} {p q : Field N}
  {U R V : Family N} {a b c h r s t L A I : ℝ} {χ : Line} {H : ℕ → ℝ}
open Shell
variable {g : E N ≃ₗᵢ[ℝ] E N} {u f : Field N} {B θ : ℝ} {M : ℕ}
open Physical Outside
variable {i j : Fin N} {F : E N →ₗ[ℝ] E N}
open Flatten
variable {m j₀ : ℕ} {w v₀ e₀ : E N} {F₀ G₀ : Field N}

lemma scale_deriv (hp : Solid (l+1) p) (ht : t ≠ 0) (x w : E N) :
    D p w (t • x) = t^l * D p w x := by
  have ha : HasDerivAt (fun s : ℝ => x + s • w) w 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add x
  have h₁ := (hp.reg.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 (ha.const_smul t)
  have h₂ := ((hp.reg.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 ha).const_mul (t^(l+1))
  have he : (fun s : ℝ => p (t • (x + s • w))) = fun s : ℝ => t^(l+1)*p (x+s • w) :=
    funext fun _ => hp.scale _ _
  simp only [Function.comp_def,Pi.smul_apply,zero_smul,add_zero,he,map_smul,smul_eq_mul] at h₁ h₂
  have hh := h₁.unique h₂
  apply mul_left_cancel₀ ht
  unfold D
  rw [hh,pow_succ]
  ring

lemma Solid.lower (hp : Solid (l+1) p) (w : E N) : Solid l (D p w) := by
  have hs : ContDiff ℝ ∞ (D p w) := contDiff_iff_contDiffAt.mpr
    (fun _ => Zoom.D_inf hp.reg.contDiffAt _)
  refine ⟨hs,fun x => ?_,fun t x => ?_⟩
  · rw [Zoom.lap_D hp.reg.contDiffAt,show Lap p = (0:Field N) from funext hp.lap]
    simp [D]
  by_cases ht : t = 0
  · subst t
    have hf : Continuous (fun t : ℝ => D p w (t • x)) :=
      hs.continuous.comp (continuous_id.smul continuous_const)
    have hg : Continuous (fun t : ℝ => t^l * D p w x) := by fun_prop
    apply tendsto_nhds_unique_of_eventuallyEq (hf.tendsto 0 |>.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))) (hg.tendsto 0 |>.mono_left nhdsWithin_le_nhds)
    filter_upwards [eventually_mem_nhdsWithin] with s hs
    exact scale_deriv hp (ne_of_gt hs) x w
  exact scale_deriv hp ht _ _

end Corner.Harmonic
