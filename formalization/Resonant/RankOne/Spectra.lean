module
public import Resonant.RankOne.Spectrum

@[expose] public noncomputable section
namespace Corner.RankOne
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 380000
variable {N : ℕ} {d : Data N} {y : E N} {r C h : ℝ}
open Physical Nonlinear Folds Reduce Crossing Away Isolate
variable {B : Base N} {f g φ ψ : Field N} {u v w p q z : X B} {U F : Family N}
    {a b c k t ε s x : ℝ} {i j n : ℕ}
variable {ι : Type} {R : Regime ι} {H : ℕ → ℝ} {τ : ι → ℝ} {L A₀ : ℝ}
   {I : ι → ℕ} {V₁ P₁ Q₁ W₁ : ι → X B} {α β κ : ι → ℝ} {flat : Bool}
variable {D T m : ℝ} {V : Normal} {Ω : Set (E N)} {M : ℕ} {θ : ℝ}


open Corner.Germ
variable {J : ℕ → ℕ} {K H₀ δ p₀ : ℝ} {W : ℝ × ℝ → Field N}

namespace Prepared
variable (hp : Prepared B U H J L A₀ c)
include hp

lemma profiles_small (hd : Scaled B U hp.down J (4*K)) :
    ∀ᶠ T : ℝ in atTop, ∀ᶠ p : ℝ in atTop, ∀ᶠ j in atTop, ∀ t : ℝ, |t| ≤ H j^p →
      ∀ x : ℝ, |x| ≤ H j^T →
      ‖profile B U (J j) (timeH (H j) t) ((H j^K)^4) x‖ < H j^L/8 := by
  have hg := Isolate.small (Size.wave_cost hd) L (show (0:ℝ) < 1/8 by norm_num)
  filter_upwards [narrow_iff.mp hg] with T ht
  filter_upwards [short_iff.mp (boxes_iff.mp ht)] with p hh
  filter_upwards [hh] with j hj t ht x hx
  rw [← to_power (hp.down.1 _),div_eq_inv_mul]
  have hs := hj t ht x hx
  rw [one_div] at hs
  exact hs

lemma spectra (hr : Controlled B U hp.down J K) (hd : Scaled B U hp.down J (4*K)) :
    ∀ᶠ T : ℝ in atTop, ∀ᶠ b : ℝ in atTop, ∀ᶠ p : ℝ in atTop, ∀ᶠ j in atTop,
      ∃ F W, SpectralStrip B U (H j) (J j) L A₀ c K T p b F W := by
  filter_upwards [hp.strips hr hd,hp.profiles_small hd] with T hs ht
  filter_upwards [ScalarModel.domains hr T L] with b hb
  filter_upwards [hs,ht,short_iff.mp hb] with p hs ht hb
  filter_upwards [hs,ht,hb] with j hs ht hb
  obtain ⟨F,W,h⟩ := hs
  exact ⟨F,W,h,hb,ht⟩
end Prepared

theorem physical_spectra (B : Base N) (hv : Calibrated V) (hD : Label B.d Ω)
    (hu : Reference V B.d Ω U) (hi : Isolated B.d U H L A₀ 1) :
    ∃ c J, Prepared B U H J L A₀ c ∧
      ∀ᶠ K : ℝ in atTop, Controlled B U hi.1 J K ∧ Scaled B U hi.1 J (4*K) ∧
        ∀ᶠ T : ℝ in atTop, ∀ᶠ b : ℝ in atTop, ∀ᶠ p : ℝ in atTop, ∀ᶠ j in atTop,
          ∃ F W, SpectralStrip B U (H j) (J j) L A₀ c K T p b F W ∧
            GraphSpectrum B.d U (H j) L T p b (scalarChart B U (J j) (H j) (H j^K) F W)
              (continuation B U (J j) (H j) (H j^K)) := by
  obtain ⟨c,J,hp⟩ := prepare B hv hD hu hi
  refine ⟨c,J,hp,?_⟩
  filter_upwards [hp.powers] with K h
  refine ⟨h.1,h.2,?_⟩
  filter_upwards [hp.spectra h.1 h.2] with T hT
  filter_upwards [hT] with b hb
  filter_upwards [hb] with p hp
  filter_upwards [hp] with j hj
  obtain ⟨F,W,hs⟩ := hj
  exact ⟨F,W,hs,hs.spectrum⟩

end Corner.RankOne
