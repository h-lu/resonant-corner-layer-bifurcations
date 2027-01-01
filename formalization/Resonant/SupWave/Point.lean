module
public import Resonant.SupWave.Majorant

@[expose] public noncomputable section
namespace Corner.SupWave
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Words
open Away WaveBounds
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {c C h t k a b z x : ℝ} {i j n m l : ℕ} {α β : ℂ}
  {f g u w : Wave} {s r : List Letter} {D : Letter} {p : Orbit.Plane}
  {A : RaySeries.Terms} {d₁ : Data 2} {D₁ : Set (Corner.E 2)}
  {ι : Type} {R : Regime ι} {F G : ι → Wave}
  {K B : Wave → ℝ} {φ : Orbit.Plane → ℂ}
open Orbit


def cost (φ : Plane → ℂ) := ‖localTest φ‖ * Real.sqrt period

lemma cost_nn (φ : Plane → ℂ) : 0 ≤ cost φ := mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)

lemma mean_bound (φ : Plane → ℂ) (hf : rapidWave f) (p : Plane) :
    ‖mean φ (rep f) p.1 p.2‖ ≤ cost φ * waveNorm f := by
  change ‖localTest φ (action (p,0) (rep f))‖ ≤ _
  refine ((localTest φ).le_opNorm _).trans_eq ?_
  rw [LinearIsometry.norm_map,cost,(read (mem hf)).normalized,mul_assoc,
    mul_div_cancel₀ _ (Real.sqrt_pos.mpr Meridian.positive).ne']

lemma add_z (hf : rapidWave f) (p : Plane) (z x : ℝ) :
    HasDerivAt (fun t => f (t+p.1) (x+p.2)) (dz f (z+p.1) (x+p.2)) z := by
  simpa only [one_smul,Function.comp_def] using (has_dz hf (z+p.1) (x+p.2)).scomp z
    ((hasDerivAt_id' z).add_const p.1)

lemma add_x (hf : rapidWave f) (p : Plane) (z x : ℝ) :
    HasDerivAt (fun t => f (z+p.1) (t+p.2)) (dx f (z+p.1) (x+p.2)) x := by
  simpa only [one_smul,Function.comp_def] using (has_dx hf (z+p.1) (x+p.2)).scomp x
    ((hasDerivAt_id' x).add_const p.2)

lemma point_value (hf : rapidWave f) (p : Plane) :
    (mean 1 (rep f) p.1 p.2 + mean coefficientX (rep (dx f)) p.1 p.2) +
    (mean coefficientZ (rep (dz f)) p.1 p.2 +
      mean (coefficientX*coefficientZ) (rep (dx (dz f))) p.1 p.2) = f p.1 p.2 := by
  have he := square_reduce (shift_rapid hf p).1.continuous
    (shift_rapid (dz_rapid hf) p).1.continuous (shift_rapid (dx_rapid hf) p).1.continuous
    (shift_rapid (dx_rapid (dz_rapid hf)) p).1.continuous
    (add_z hf p) (add_x hf p) (add_x (dz_rapid hf) p)
  rw [mean_apply (φ := 1) continuous_const hf,mean_apply coeffX_cont (dx_rapid hf),
    mean_apply coeffZ_cont (dz_rapid hf),
    mean_apply (coeffX_cont.mul coeffZ_cont) (dx_rapid (dz_rapid hf))]
  simpa only [Function.uncurry,shift,Pi.one_apply,one_mul,Pi.mul_apply,mul_assoc,zero_add] using he

lemma valuation :
    ∃ K, Majorant K ∧ ∀ ⦃f : Wave⦄, rapidWave f → ∀ z x, ‖f z x‖ ≤ K f := by
  refine ⟨_,((Majorant.scale (cost_nn 1) (.word [])).add
    (.scale (cost_nn coefficientX) (.word [.angle]))).add
      ((Majorant.scale (cost_nn coefficientZ) (.word [.vertical])).add
        (.scale (cost_nn (coefficientX*coefficientZ)) (.word [.angle,.vertical]))),?_⟩
  intro f hf z x
  let p := (z,x)
  rw [← show _ = f z x from point_value hf p]
  exact (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans
    (add_le_add (mean_bound _ hf p) (mean_bound _ (dx_rapid hf) p)))
    ((norm_add_le ..).trans (add_le_add (mean_bound _ (dz_rapid hf) p)
      (mean_bound _ (dx_rapid (dz_rapid hf)) p))))


end Corner.SupWave
