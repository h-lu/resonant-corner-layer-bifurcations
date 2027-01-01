module
public import Resonant.RankOne.RootBounds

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

structure Precise (B : Base N) (U : Family N) (h : ℝ) (i : ℕ)
    (L A₀ c K T p b e : ℝ) (F : Family N) (W : ℝ × ℝ → Field N) : Prop
    extends SpectralStrip B U h i L A₀ c K T p b F W where
  accurate : ∀ t : ℝ, |t| ≤ h^p → Accuracy B U i h (h^K) t e

namespace Precise
variable {e : ℝ} (hs : Precise B U H₀ i L A₀ c K T p₀ b e F W)
include hs

lemma root (ht : |t| ≤ H₀^p₀) :
    RootEstimates B.d H₀ t L e (scalarChart B U i H₀ (H₀^K) F W) :=
  hs.estimates ht (hs.accurate _ ht)

lemma scale (ht : |t| ≤ H₀^p₀) :
    let χ := scalarChart B U i H₀ (H₀^K) F W
    ContDiffAt ℝ ∞ χ.s t ∧ 0 < χ.s t ∧ |χ.s t - 1| ≤ e :=
  ⟨(hs.domain ht).smooth_scale (hs.reg _ ht).1,
    (ScalarModel.series (X B)).scale_pos (hs.domain ht).center.factor,(hs.accurate t ht).1⟩

lemma rectangle (ht : |t| ≤ H₀^p₀) :
    let χ := scalarChart B U i H₀ (H₀^K) F W
    ContinueMode B.d U H₀ t χ.toRealChart ∧ Minimum B.d U H₀ t (H₀^T) χ.toRealChart ∧
    RootEstimates B.d H₀ t L e χ ∧ ContDiffAt ℝ ∞ χ.m t ∧
      ContDiffAt ℝ ∞ χ.s t ∧ 0 < χ.s t ∧ |χ.s t - 1| ≤ e :=
  ⟨hs.continued ht,hs.minimum ht,hs.root ht,(hs.complete ht).smooth,hs.scale ht⟩
end Precise

lemma Prepared.precise (hp : Prepared B U H J L A₀ c) (D : ℝ) :
    ∀ᶠ K : ℝ in atTop, Controlled B U hp.down J K ∧ Scaled B U hp.down J (4*K) ∧
      ∀ᶠ T : ℝ in atTop, ∀ᶠ b : ℝ in atTop, ∀ᶠ p : ℝ in atTop, ∀ᶠ j in atTop,
        ∃ F W, Precise B U (H j) (J j) L A₀ c K T p b (H j^D) F W := by
  filter_upwards [hp.powers,hp.accuracy D] with K h hk
  refine ⟨h.1,h.2,?_⟩
  filter_upwards [hp.spectra h.1 h.2] with T hT
  filter_upwards [hT] with b hb
  filter_upwards [hb,hk] with p hp ht
  filter_upwards [hp,ht] with j hj ha
  obtain ⟨F,W,hs⟩ := hj
  exact ⟨F,W,hs,ha⟩

theorem physical_estimates (B : Base N) (hv : Calibrated V) (hD : Label B.d Ω)
    (hu : Reference V B.d Ω U) (hi : Isolated B.d U H L A₀ 1) (D : ℝ) :
    ∃ c J, Prepared B U H J L A₀ c ∧
      ∀ᶠ K : ℝ in atTop, ∀ᶠ T : ℝ in atTop, ∀ᶠ b : ℝ in atTop, ∀ᶠ p : ℝ in atTop,
        ∀ᶠ j in atTop, ∃ F W, Precise B U (H j) (J j) L A₀ c K T p b (H j^D) F W ∧
          let χ := scalarChart B U (J j) (H j) (H j^K) F W
          GraphSpectrum B.d U (H j) L T p b χ (continuation B U (J j) (H j) (H j^K)) ∧
          ∀ t : ℝ, |t| ≤ H j^p →
            ContinueMode B.d U (H j) t χ.toRealChart ∧ Minimum B.d U (H j) t (H j^T) χ.toRealChart ∧
            RootEstimates B.d (H j) t L (H j^D) χ ∧ ContDiffAt ℝ ∞ χ.m t ∧
            ContDiffAt ℝ ∞ χ.s t ∧ 0 < χ.s t ∧ |χ.s t - 1| ≤ H j^D := by
  obtain ⟨c,J,hp⟩ := prepare B hv hD hu hi
  refine ⟨c,J,hp,?_⟩
  filter_upwards [hp.precise D] with K h
  filter_upwards [h.2.2] with T hT
  filter_upwards [hT] with b hb
  filter_upwards [hb] with p hp
  filter_upwards [hp] with j hj
  obtain ⟨F,W,hs⟩ := hj
  exact ⟨F,W,hs,hs.spectrum,fun _ ht => hs.rectangle ht⟩

end Corner.RankOne
