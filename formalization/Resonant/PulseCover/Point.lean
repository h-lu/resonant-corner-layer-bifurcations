module
public import Resonant.PulseCover.Inverse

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

def Sandwich (d : Data N) (D : Set (E N)) (U : Family N) (b : ℝ) (M : ℕ) (h H m u : ℝ) :=
  (∀ g, Layer d D b M 0 h g → ∀ z ∈ d.closed, |diff U h g z| < H^m) ∧
  ∀ g, Solves d h g → SupLE d (diff U h g) (H^u) → Layer d D b M 0 h g

def Tiny (B : Base N) (d : Data N) (U : Family N) (χ : RealChart N) (H δ u t : ℝ) :=
  ∀ y, y^2 = -χ.m t →
    ‖waveD B χ t (PulseRoot.back B d U χ H δ t y)‖ ≤ H^u

theorem covers (hs : ∀ t ∈ timeBox H p, Ready B (B.d.mean φ) U σ.toRealChart H L T δ β c t)
    (ht : |t| < H^p) (hR : Radius B H δ T m c)
    (h₁ : Sandwich (B.d.mean φ) D U b M (timeH H t) H m u)
    (h₂ : Tiny B (B.d.mean φ) U σ.toRealChart H δ u t) :
    ExactSlice (B.d.mean φ) D b M 0 (timeH H t) (fun y => y^2 = -σ.m t)
      ((canonical B (B.d.mean φ) U σ H δ).u t) := by
  have s := hs _ (abs_le.mp ht.le)
  have hp := PulseSheet.ready (A := s.slice.physical) hs
  refine ⟨fun y hy => h₁.2 _ (hp.solves ht.le hy) ?_,fun f hf => ?_⟩
  · let x := PulseRoot.back B (B.d.mean φ) U σ.toRealChart H δ t y
    have hx : |x| < H^T := (hp.root_x ht.le hy).1
    intro z hz
    change |diff U (timeH H t) (lift U (timeH H t) (σ.w t x)) z| ≤ H^u
    rw [diff_lift U s.slice.time, s.slice.wave_real hx.le ⟨z,hz⟩,← Real.norm_eq_abs]
    exact (ContinuousMap.norm_coe_le_norm _ _).trans (h₂ _ hy)
  · obtain ⟨x,hx,he⟩ := backward s hR hf.2.1.1 (h₁.1 _ hf)
    exact ⟨x,⟨hx,he⟩,fun y hy => hp.unique ht (hp.root _ ht.le x hx).le
      (hp.root _ ht.le y hy.1).le (he.symm.trans hy.2)⟩


end Corner.PulseCover
