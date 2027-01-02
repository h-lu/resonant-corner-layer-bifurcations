module
public import Resonant.Orbit.Recover

@[expose] public noncomputable section
namespace Corner.Orbit
open Set Filter Topology MeasureTheory
open scoped ContDiff Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {f g w u : Wave} {U V W : WaveJet} {M : Cylinder} {v : Normal}
  {a b c h z x t ε : ℝ} {s : ℂ} {i j k m n : ℕ} {p q : ℝ × ℝ}
open Meridian
variable {S : Scale} {y y₁ : H} {v₀ v₁ : graph S.A}
variable {r r₀ r₁ : Param}


theorem regular (b : Strip.Bound S M h) (m : ℕ) : Meridian.Regular (b.problem m) :=
  regular_of_smooth b (fun _ => smooth_iff.mp) m

theorem cylinder (hv : Calibrated v) (d : Strip.Valid M h) : CylinderSpectrum v M h := by
  obtain ⟨S,hs⟩ := scale hv.1
  exact (d.bound S).spectrum hs (regular _)

lemma valid_all {n : ℕ} {M : Fin n → Cylinder} (hs : ∀ i, ModelSmooth (M i)) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ i, Strip.Valid (M i) h :=
  Filter.eventually_all.mpr fun i => Strip.valid (hs i)

theorem cylinders (hv : Calibrated v) {n : ℕ} {M : Fin n → Cylinder}
    (hs : ∀ i, ModelSmooth (M i)) :
    MeridianCore ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ i, CylinderSpectrum v (M i) h :=
  ⟨Meridian.core,(valid_all hs).mono fun _ d i => cylinder hv (d i)⟩


end Corner.Orbit
