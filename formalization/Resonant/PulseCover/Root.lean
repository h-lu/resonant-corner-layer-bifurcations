module
public import Resonant.PulseCover.Point

@[expose] public noncomputable section
namespace Corner.PulseCover
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
open Directional Corner.Germ Corner.Separation
variable {ι : Type} {R : Regime ι} {n k i j : ℕ}
  {N : ℕ} {B : Base N} {d : Data N} {U : Family N} {χ : RealChart N} {f : ι → RealPath N}
  {H t h K T β p L A₀ δ c ε b y x Y P W : ℝ}
open Turning
variable {A : Base N} {ξ : ℝ → Line} {σ : ScalarChart N} {z : E N} {r a u : ℝ}
open PulseSheet
variable {φ ψ g : Field N} {w : X B} {D : Set (E N)} {m : ℝ} {M : ℕ}

def Bound (B : Base N) (d : Data N) (U : Family N) (χ : RealChart N) (H δ u t : ℝ) :=
  ∀ y, y^2 = -ScalarModel.minimum (parD B d U χ H δ) (spanD B χ δ) t →
    ‖waveD B χ t (PulseRoot.back B d U χ H δ t y)‖ ≤ H^u

lemma tiny (s : Ready B d U χ H L T δ β c t) (h : Bound B d U χ H δ u t) :
    Tiny B d U χ H δ u t := by
  intro y hy
  rw [s.complete.minimum] at hy
  exact h _ hy

lemma root (s : Source B R L A₀ T p f) (hc : ControlAt B R f K) (u : ℝ) :
    ∀ᶠ P in atTop, ∀ᶠ i in R.l, ∀ t ∈ times R P i,
      Bound B ((f i).data 0) ((f i).ref 0) ((f i).graph 0) (R.h i) (R.h i^K) u t := by
  have hw : Cost (narrow (narrow R)) true (amplitudePath B f) :=
    RankOne.pull s.wave_flat (reindex R p) (fun _ => rfl)
  obtain ⟨W,hW⟩ := (narrow_iff.mp (hw u)).exists
  filter_upwards [opens ((Morse.Rates.finite hc W).and (boxes_iff.mp hW))] with P hP
  filter_upwards [over_iff.mp hP] with i hi t ht y hy
  obtain ⟨h₁,h₂⟩ := hi _ ht
  exact h₂ _ (h₁.2 y hy).1.le


end Corner.PulseCover
