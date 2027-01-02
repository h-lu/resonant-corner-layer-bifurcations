module
public import Resonant.ShapeSpeed.Selector

@[expose] public noncomputable section
namespace Corner.ShapeSpeed
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}
open ShapeStrip GroundBand Rayleigh
variable {B : Block v P} {u : graph S.A} {σ τ : Bool} {γ D : ℝ}

structure Control (B : Block v P) (S : Scale) (q : Plane) (γ C D : ℝ) : Prop
    extends GroundBand.Comparison v S (B.Y q.1) q.2 γ C where
  reg : B.OpenAt q.1 q.2
  inside : q.1 ∈ B.K
  dot : ∀ σ, Compressed (B.Y q.1) q.2 (variation B S σ q) D

lemma scale_deriv {f : Line} (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun t => f (x * Real.exp t)) (logD 1 f x) 0 := by
  rw [logD,iteratedDeriv_one]
  exact (DifferentiableAt.comp 0 (g := f) (f := fun t => x * Real.exp t)
    (by simpa using hf) (by fun_prop)).hasDerivAt

namespace Control
variable (H : Control B S (ρ,h) γ C D)
include H

lemma ordered (n m : ℕ) (s : Bool) :
    COrdered v (B.Y ρ) h m (modeIndex n s) (B.levels ρ h n m s) :=
  (B.exact_levels H.valid).ordered n m s

lemma band (hc : c ≤ γ/8) (hn : NearEnergy v (B.Y ρ) (B.levels ρ) c h n m) (τ : Bool) :
    LevelAt v S (B.Y ρ) h γ C (value B n m τ (ρ,h)) n m :=
  H.near H.ordered (B.beta H.inside) hc hn τ

theorem time (hc : c ≤ γ/8) (hn : NearEnergy v (B.Y ρ) (B.levels ρ) c h n m)
    (hd : DifferentiableAt ℝ (fun t => B.levels ρ t n m τ) h) :
    WaveSpeed (B.Y ρ) (B.levels ρ) h (cost v S γ C D) n m τ :=
  ⟨hd,estimate (q := (ρ,h)) H.reg (H.band hc hn τ) (H.dot true) (scale_deriv hd)⟩

theorem shape (hc : c ≤ γ/8) (hn : NearEnergy v (B.Y ρ) (B.levels ρ) c h n m)
    (hd : DifferentiableAt ℝ (fun r => B.levels r h n m τ) ρ) :
    |logD 1 (fun r => B.levels r h n m τ) ρ - 2*(meridianK (B.Y ρ) h n)^2| ≤
      cost v S γ C D*h^2 := by
  have he := estimate (q := (ρ,h)) H.reg (H.band hc hn τ) (H.dot false) (scale_deriv hd)
  simpa only [spin,Bool.false_eq_true,↓reduceIte,add_zero] using he

end Control

end Corner.ShapeSpeed
