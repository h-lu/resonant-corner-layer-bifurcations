module
public import Resonant.WaveFrame.Exchange

@[expose] public noncomputable section
namespace Corner.WaveFrame
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open RayPath (State spatial Symbol)
variable {n m : ℕ} {x y p q v w : E n} {r t h C : ℝ} {z : State n} {A : Symbol n}
open PathCalc (Arc path primitive post)
open WavePhase (Phase Chord linear)
open Virial (divergence)
open Physical (standard)
variable {F : Phase A} {b : Chord n} {u : E n × E n} {k : ℕ} {θ : ℝ}
open WaveDecay (Region root error kernel envelope)
open Real (cos sin)
open scoped Real FourierTransform SchwartzMap
variable {f g : E n → ℝ} {K D : Set (E n)} {R : Region F r}

theorem bound (H : Region F r) :
    ∃ C > 0, ∀ h > 0, ∀ K ⊆ closedBall (0:E n) r, IsCompact K →
    ∀ f : Field n, ContDiff ℝ ∞ f → (∀ x ∉ K, f x = 0) →
    Integrable (density F K h f) ∧
      |(∫ p, density F K h f p) - (2*π*h)^n * ∫ x in K, (f x)^2| ≤
        C*h*((2*π*h)^n * ∫ x in K, (f x)^2) := by
  obtain ⟨C,hC,h₀⟩ := H.decay_bound
  have hm := WaveDecay.mass_nonneg n
  refine ⟨C * WaveDecay.mass n / (2*π)^n + 1,by positivity,?_⟩
  intro h hh K hs hk f hf ho
  obtain ⟨hl,he⟩ := plancherel hk hf ho hh
  obtain ⟨hd,hq⟩ := exchange hk hf.continuous F h fun x hx y hy => H.good _ (hs hx) _ (hs hy)
  have hi : Integrable (density F K h f) := by simpa using hd.add hl
  refine ⟨hi,?_⟩
  rw [← he,← integral_sub hi hl,hq,he]
  have hb (u : State n) (hu : u ∈ K ×ˢ K) :
      |kernel F h u.1 u.2| ≤ C*h * WaveDecay.scale h u := h₀ _ (hs hu.1) _ (hs hu.2) h hh
  refine (WaveDecay.schur hk hf.continuous.continuousOn hh (G := fun u =>
    kernel F h u.1 u.2) (by positivity) hb).trans ?_
  have hz : 0 ≤ (∫ x in K, (f x)^2) := integral_nonneg fun _ => sq_nonneg _
  rw [add_mul,add_mul]
  refine le_trans (le_of_eq ?_) (le_add_of_nonneg_right (by positivity))
  rw [mul_pow (2*π) h]
  field_simp

end Corner.WaveFrame
