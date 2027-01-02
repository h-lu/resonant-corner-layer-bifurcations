module
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

@[expose] public noncomputable section
namespace Corner.Quadratic
open Set Filter Topology Metric
open scoped Classical ContDiff
set_option autoImplicit false
set_option maxHeartbeats 250000
variable {𝕜 : Type} [RCLike 𝕜]
variable {D Y : Type} [NormedAddCommGroup D] [NormedSpace 𝕜 D]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

variable {F : D × Y → Y}

/-- Analytic solution with the parameters and right-hand side as independent
inputs. The nonlinearity has zero differential at the origin. -/
structure Local (𝕜 : Type) [RCLike 𝕜] {D Y : Type}
    [NormedAddCommGroup D] [NormedSpace 𝕜 D] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (F g : D × Y → Y) : Prop where
  zero : g 0 = 0
  smooth : ContDiffAt 𝕜 ω g 0
  solves : ∀ᶠ x in 𝓝 (0 : D × Y), g x + F (x.1,g x) = x.2
  left : ∀ᶠ x in 𝓝 (0 : D × Y), g (x.1,x.2 + F x) = x.2

def chart (F : D × Y → Y) (x : D × Y) := (x.1,x.2+F x)

lemma local_solve [CompleteSpace D] [CompleteSpace Y]
    (hF : ContDiffAt 𝕜 ω F 0) (h₀ : F 0 = 0) (hD : HasFDerivAt F (0 : D × Y →L[𝕜] Y) 0) :
    ∃ g, Local 𝕜 F g := by
  have hf : ContDiffAt 𝕜 ω (chart F) 0 :=
    contDiffAt_fst.prodMk (contDiffAt_snd.add hF)
  have hz : chart F 0 = 0 := by simp [chart,h₀]
  let L := ContinuousLinearEquiv.refl 𝕜 (D × Y)
  have hd : HasFDerivAt (chart F) (L : D × Y →L[𝕜] D × Y) 0 := by
    have hh := (hasFDerivAt_fst (𝕜 := 𝕜) (p := (0:D × Y))).prodMk
      ((hasFDerivAt_snd (p := (0:D × Y))).add hD)
    rw [add_zero] at hh
    exact hh
  have hk : (ω : ℕ∞ω) ≠ 0 := by simp
  let G := hf.localInverse hd hk
  have ht := hf.hasStrictFDerivAt hd hk
  have he : G (chart F 0) = 0 := ht.localInverse_apply_image
  have hg : ContDiffAt 𝕜 ω G (chart F 0) := hf.to_localInverse hd hk
  have hr : ∀ᶠ y in 𝓝 (chart F 0), chart F (G y) = y := ht.eventually_right_inverse
  rw [hz] at he hg hr
  refine ⟨fun x => (G x).2,congrArg Prod.snd he,hg.snd,?_,?_⟩
  · filter_upwards [hr] with y hy
    have hp : (G y).1 = y.1 := (congrArg Prod.fst hy : (chart F (G y)).1 = y.1)
    have h : (G y).2 + F (G y) = y.2 := congrArg Prod.snd hy
    simpa only [← hp] using h
  · have hb : ∀ᶠ x in 𝓝 (0 : D × Y), G (chart F x) = x := ht.eventually_left_inverse
    exact hb.mono fun _ h => congrArg Prod.snd h

end Corner.Quadratic
