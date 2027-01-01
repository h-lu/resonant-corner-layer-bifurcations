module
public import Resonant.PulseMatch.Peak

@[expose] public noncomputable section
namespace Corner.PulseMatch
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
open Locality
variable {ι : Type} {R : Regime ι} {i j k n : ℕ}
  {N : ℕ} {B : Base N} {d : Data N} {D : Set (E N)} {U V F G : Family N}
  {φ ψ f g : Field N} {z w q u : X B} {v : Normal}
  {a b c r t s' h κ γ L K ε η : ℝ} {x y : E N}
  {I : ι → ℕ} {α β : ι → ℝ} {Φ Ψ : ι → Field N} {Y W : ι → Family N}
  {H ν : ℕ → ℝ} {J : ℕ → ℕ} {Ψ₀ : ℕ → Field N}
open RingGap Annulus FiniteMean
variable {A₀ W₀ : Past N} {p : Pulses N} {r₀ r₁ : Controls}
  {P : Controls → Field N} {C : Controls → Family N} {Y₀ : Set (Field N)} {m : ℕ} {d₀ J₂ ρ : ℝ}
open Directional Corner.Complement
variable {Ξ : ℕ → Controls → ScalarChart N} {χ : RealChart N} {T pwr : ℝ}
  {μ : Line} {Z₁ X₁ : ℝ → X B} {G₁ : ℝ → Field N}
open PulseLine
variable {τ : ι → ℝ} {e₀ z₀ : ι → X B} {f₀ : ι → RealPath N}
  {δ : ι → ℝ} {u₁ : ι → Controls}
open Mixed
variable {R₀ : Regime ι} {P₁ P₂ : ι → ℝ → X B} {Λ : ι → Line}
variable {hh : Down p.H}
open PulseCoeff Up
variable {O : Opens (ℝ × ℝ)} {E₀ : ℝ × ℝ → Field N} {Z₀ : ℝ × ℝ → X B}
  {l : ℕ} {j₀ : ControlLine} {σ : ι → ℝ} {π₀ : ι → ControlLine}
variable (q₀ : PulseCoeff.Selected B v D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀ J)
variable {R₁ : Refs N} {W₁ : Jets N} {χ₁ χ₂ : Line} {b₀ : ℝ} {S : Set (Data N)}
  {r₂ : Controls} {M : Coeff N} {h₀ : ℝ}

open Control
variable (c₀ : Setting v d p R₁ W₁)


/-- Data for comparing an adjusted sheet to a single reference along all control lines. -/
structure Estimate (d : Data N) (K : Set (E N)) (h : ℝ) (G Q T : Controls → Field N)
    (n : ℕ) : Prop where
  pos : 0 < h
  small : h ≤ 1/2
  reg : ∀ r, Box r → ClassicalField d (G r)
  first : ∀ r u, Box r → Box u → (∃ w, FieldVariation d d.closed (fun t => G (move r u t)) w) ∧
    (∀ᶠ t in 𝓝 (0:ℝ), Neumann d (G (move r u t)))
  core : ∀ x ∈ K, Bound (fun r => G r x) (h^(n+5))
  low : ∀ r, Box r → ∀ x ∈ d.closed, x ∉ K → h ≤ Q r x
  coeff : ∀ x ∈ d.closed, Bound (fun r => Q r x) ((h^2)⁻¹)
  forcing : ∀ x ∈ d.closed, Bound (fun r => T r x) (h^(n+5))
  equation : ∀ r u, Box r → Box u → ∀ᶠ t in 𝓝 (0:ℝ), ∀ x ∈ d.closed,
      -h^2 * Lap (G (move r u t)) x + Q (move r u t) x * G (move r u t) x = T (move r u t) x

namespace Estimate
variable {K : Set (E N)} {G Q T : Controls → Field N} (e : Estimate d K h G Q T n)
include e

lemma value (hd : Geometry d) (hr : Box r₀) : SupLE d (G r₀) (h^(n+4)) := by
  have hp := e.pos
  apply peak hd (e.reg _ hr) hp (by positivity) _ (e.low _ hr)
  · intro x hx
    have he := (e.equation _ _ hr hr).self_of_nhds x hx
    rw [move_zero] at he
    rw [he,← pow_succ']
    exact (Bound.real.mp (e.forcing _ hx) _ hr).1
  · intro x hx _
    exact (Bound.real.mp (e.core _ hx) _ hr).1.trans (sharpen hp e.small (by omega))

theorem bound (hd : Geometry d) (hx : x ∈ d.closed) :
    Bound (fun r => G r x) (h^n) := by
  intro r hr
  have hp := e.pos
  have hb := e.value hd hr
  refine ⟨by rw [Real.norm_eq_abs]; exact (hb _ hx).trans (sharpen hp e.small (by omega)),?_⟩
  intro u hu
  obtain ⟨⟨w,hw⟩,hn⟩ := e.first _ _ hr hu
  refine ⟨w x,hw.2.1.1 _ hx,?_⟩
  rw [Real.norm_eq_abs]
  have he : SupLE d w (h^n) := by
    apply peak hd (variation_classical hw hn) hp (by positivity) _ (e.low _ hr)
    · intro z hz
      obtain ⟨b,hb',hle⟩ := (e.coeff _ hz _ hr).2 _ hu
      obtain ⟨a,ha,hc⟩ := (e.forcing _ hz _ hr).2 _ hu
      have hl := linearize (Q := fun t => Q (move r u t)) (P := fun t => T (move r u t))
        hw hz hb' ha ((e.equation _ _ hr hu).mono fun _ hh => hh _ hz)
      rw [move_zero] at hl
      rw [hl]
      rw [Real.norm_eq_abs] at hle hc
      refine (abs_sub ..).trans ((add_le_add hc ?_).trans (budget hp e.small n))
      rw [abs_mul]
      exact mul_le_mul hle (hb _ hz) (abs_nonneg _) (by positivity)
    · intro z hz h
      obtain ⟨a,ha,hle⟩ := (e.core _ hz _ hr).2 _ hu
      rw [(hw.2.1.1 z h).unique ha]
      rw [Real.norm_eq_abs] at hle
      exact hle.trans (sharpen hp e.small (by omega))
  exact he _ hx

end Estimate


end Corner.PulseMatch
