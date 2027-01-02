module
public import Resonant.Orbit.Action

@[expose] public noncomputable section
namespace Corner.Orbit
open Set Filter Topology MeasureTheory
open scoped ContDiff Classical ComplexConjugate InnerProductSpace BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] 
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {F : E → X → Y} {u v : E} {x : X} {c : ℝ}


/-- Local parameter bounds uniform over the spatial variable. -/
structure Uniform (F : E → X → Y) : Prop where
  smooth : ContDiff ℝ ∞ (Function.uncurry F)
  bound : ∀ i : ℕ, ∀ u, ∃ c ≥ (0:ℝ), ∀ᶠ v in 𝓝 u, ∀ x,
    ‖iteratedFDeriv ℝ i (fun t => F t x) v‖ ≤ c

def next (F : E → X → Y) (u : E) (x : X) := fderiv ℝ (fun t => F t x) u

namespace Uniform

variable (hF : Uniform F)

lemma pt (hF : Uniform F) (x : X) : ContDiff ℝ ∞ (fun t => F t x) :=
  hF.smooth.comp (contDiff_id.prodMk contDiff_const)

lemma step (hF : Uniform F) : Uniform (next F) := by
  constructor
  · have hc : ContDiff ℝ ∞ (Function.uncurry fun p : E × X => fun v : E => F v p.2) :=
      hF.smooth.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
    exact hc.fderiv contDiff_fst (by simp)
  · intro i u
    simpa only [next,norm_iteratedFDeriv_fderiv] using hF.bound (i+1) u

lemma locally (hF : Uniform F) (u : E) :
    ∃ c ≥ (0:ℝ), ∀ᶠ v in 𝓝 u, ∀ x, ‖F v x‖ ≤ c := by
  simpa only [norm_iteratedFDeriv_zero] using hF.bound 0 u

def bcf (hF : Uniform F) (u : E) : X →ᵇ Y :=
  BoundedContinuousFunction.ofNormedAddCommGroup (F u)
    (hF.smooth.continuous.comp (continuous_const.prodMk continuous_id))
    (hF.locally u).choose (hF.locally u).choose_spec.2.self_of_nhds

lemma eval (hF : Uniform F) (u : E) (x : X) : hF.bcf u x = F u x := rfl

lemma continuous (hF : Uniform F) : Continuous hF.bcf := by
  rw [continuous_iff_continuousAt]
  intro u
  obtain ⟨c,hc,hb⟩ := hF.step.locally u
  obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp hb
  have hg : ∀ᶠ v in 𝓝 u, ‖hF.bcf v - hF.bcf u‖ ≤ c * ‖v-u‖ := by
    filter_upwards [Metric.ball_mem_nhds u hδ] with v hv
    apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
    intro x
    exact (convex_ball u δ).norm_image_sub_le_of_norm_fderiv_le
      (fun t _ => (hF.pt x).differentiable (by simp) t) (fun t ht => h ht x)
      (Metric.mem_ball_self hδ) hv
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hg
      (by simpa using (((tendsto_id (α := E) (x := 𝓝 u)).sub_const u).norm.const_mul c)))

end Uniform


end Corner.Orbit
