module
public import Resonant.Rayleigh.Lipschitz

@[expose] public noncomputable section
namespace Corner.OpTime
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {P Q : Problem S} {R : Resolution P} {D : Resolution Q}
  {u w y : graph S.A} {A B T : Op S} {k i j n m : ℕ}
  {a b c h s t C K r δ ρ ε : ℝ} {M : Cylinder} {v : Normal} {L : Levels}
open Strip
variable {p : Plane} {i₀ j₀ : Axis}


variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {F : E → Plane → Y}

structure Supported (F : E → Plane → Y) (r : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ (Function.uncurry F)
  periodic : ∀ t z, Function.Periodic (fun x => F t (z,x)) period
  zero : ∀ t p, r < |p.1| → F t p = 0

namespace Supported
variable (H : Supported F r)
include H

lemma diff : Supported (Orbit.next F) r := by
  constructor
  · have he : ContDiff ℝ ∞ (Function.uncurry fun p : E × Plane => fun v : E => F v p.2) :=
      H.smooth.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
    exact he.fderiv contDiff_fst (by simp)
  · intro t z x
    exact congrArg (fun f => fderiv ℝ f t) (funext fun a => H.periodic a z x)
  intro t p hp
  rw [Orbit.next,show (fun a => F a p) = fun _ => 0 from funext (fun a => H.zero a p hp),
    fderiv_const_apply]

variable [ProperSpace E]

lemma bound (t : E) : ∃ c ≥ (0:ℝ), ∀ᶠ v in 𝓝 t, ∀ x, ‖F v x‖ ≤ c := by
  let K := Icc (-r) r ×ˢ Icc (0:ℝ) period
  have hc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨c,hc⟩ := ((isCompact_closedBall t 1).prod hc).exists_bound_of_continuousOn
    H.smooth.continuous.continuousOn
  refine ⟨|c|,abs_nonneg _,?_⟩
  filter_upwards [closedBall_mem_nhds t one_pos] with v hv x
  by_cases hx : |x.1| ≤ r
  · obtain ⟨w,hw,he⟩ := (H.periodic v x.1).exists_mem_Ico₀ Meridian.positive x.2
    change ‖F v (x.1,x.2)‖ ≤ _
    rw [he]
    exact (hc (v,x.1,w) ⟨hv,abs_le.mp hx,Ico_subset_Icc_self hw⟩).trans (le_abs_self _)
  rw [H.zero _ _ (lt_of_not_ge hx),norm_zero]
  exact abs_nonneg _

lemma uniform : Orbit.Uniform F := by
  refine ⟨H.smooth,?_⟩
  intro n
  induction n generalizing Y with
  | zero => simpa only [norm_iteratedFDeriv_zero] using H.bound
  | succ n ih =>
    simpa only [Orbit.next,norm_iteratedFDeriv_fderiv] using ih H.diff

end Supported

end Corner.OpTime
