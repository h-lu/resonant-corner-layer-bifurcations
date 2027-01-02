module
public import Resonant.Separation.Vanishing

@[expose] public noncomputable section
namespace Corner.Separation
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
variable {ι : Type} {R : Regime ι} {n k : ℕ}
  {N : ℕ} {B : Base N} {U : Family N} {χ : RealChart N} {f : ι → RealPath N}
  {H t h K T β p L A₀ δ : ℝ}
open Directional Corner.Germ
variable {P W : ℝ}

def ControlAt (B : Base N) (R : Regime ι) (f : ι → RealPath N) (K : ℝ) :=
  Morse.Rates (narrow R) (ScalarModel.form (X B)) (start (pars B R f K))
    (fun z => (R.h z.1 ^ K)^5) (start (spans B R f K))

lemma Source.controls_at (s : Source B R L A₀ T p f) :
    ∀ᶠ K : ℝ in atTop, ControlAt B R f K := by
  filter_upwards [s.controls.shrinks] with K hK
  exact s.controls.rates ((narrow R).pos.mono fun _ hi => Real.rpow_pos_of_pos hi K)
    (Cost.power (narrow R) K) (inv_power (narrow R) K) hK

lemma Source.decays (s : Source B R L A₀ T p f) :
    ∀ᶠ K : ℝ in atTop, ∀ᶠ P : ℝ in atTop, Tendsto (start (pars B R f K)) (during R P).l (𝓝 0) := by
  filter_upwards [powers_iff.mp (s.controls.params_flat 1)] with K hK
  filter_upwards [opens hK] with P hP
  exact squeeze_zero_norm' hP ((during R P).rpow one_pos)

def Background (B : Base N) (R : Regime ι) (f : ι → RealPath N) (K W L β P : ℝ) :=
  ∀ᶠ i in R.l, ∀ t ∈ times R P i,
    ScalarModel.Interior (pars B R f K i 0 t) ((R.h i ^ K)^5) (spans B R f K i 0 t)
      (R.h i ^ W) (R.h i ^ L) (R.h i ^ β) ∧
    |(ScalarModel.form (X B)).center (pars B R f K i 0 t) ((R.h i ^ K)^5)| < R.h i ^ W

lemma ControlAt.disks (s : ControlAt B R f K) (W L : ℝ) :
    ∀ᶠ β : ℝ in atTop, ∀ᶠ P : ℝ in atTop, Background B R f K W L β P := by
  filter_upwards [ScalarModel.domains s W L] with β hβ
  filter_upwards [opens (hβ.and (negligible (Morse.Rates.center_flat s) W))] with P hP
  exact over_iff.mp hP
end Corner.Separation
