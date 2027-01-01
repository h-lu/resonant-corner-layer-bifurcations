module
public import Resonant.Orbit.Confining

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

variable {T P : Op S} {D : Param → Op S}
open Strip
variable {F : Plane → ℝ} {i₀ j₀ : Axis} {I : Finset Index}

def family (S : Scale) (M : Cylinder) (h : ℝ) (m : ℕ) (a c : ℝ) (I : Finset Index) (r : Param) :
    Op S :=
  plus S (plus S (rotateCentral S M h r + rotatePatch S M h r) ((h*m)^2)) (-a) +
    (c:ℂ) • rotateBlock S I r

lemma matched_family (d : Valid M h) (S : Scale) (m : ℕ) (a c : ℝ) (I : Finset Index) (r : Param) :
    Matches (adjust S (operator S M h m) a c I) (family S M h m a c I r) r :=
  ((((matched_central S M h r).add (matched_patch d S r)).plus _).plus _).add
    ((matched_block S I r).smul _)

lemma smooth_family (d : Valid M h) (S : Scale) (m : ℕ) (a c : ℝ) (I : Finset Index) :
    ContDiff ℝ ∞ (family S M h m a c I) :=
  ((((smooth_central S M h).add (smooth_patch d S)).add contDiff_const).add contDiff_const).add
    ((smooth_scale (E := Op S) (c:ℂ)).comp (smooth_block S I))

theorem smooth_solution (d : Valid M h)
    (hi : Strong (adjust S (operator S M h m) a c I)) (hf : rapidWave f)
    (he : adjust S (operator S M h m) a c I v₀ = dual S (rep f)) : Smooth (J S.A v₀) :=
  solution_smooth hi (smooth_family d S m a c I) (matched_family d S m a c I 0).zero
    (matched_family d S m a c I) (smooth_action hf).contDiffAt he

lemma regular_of_smooth (b : Strip.Bound S M h)
    (hc : ∀ y, Smooth y → ∃ g, rapidWave g ∧ Rep y g) (m : ℕ) :
    Meridian.Regular (b.problem m) :=
  ready_regular _ fun _ _ _ hi _ _ hf he => hc _ (smooth_solution b.valid hi hf he)


end Corner.Orbit
