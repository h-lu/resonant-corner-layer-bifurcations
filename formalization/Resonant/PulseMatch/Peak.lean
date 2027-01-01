module
public import Resonant.PulseMatch.Variation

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
variable {τ : ι → ℝ} {e z₀ : ι → X B} {f₀ : ι → RealPath N}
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


lemma peak {K : Set (E N)} (hd : Geometry d) (hf : ClassicalField d f)
    (hp : 0 < h) (ha : 0 ≤ a) (hc : ∀ x ∈ K, x ∈ d.closed → |f x| ≤ a)
    (hl : ∀ x ∈ d.closed, x ∉ K → h ≤ g x)
    (he : ∀ x ∈ d.closed, |-h^2 * Lap f x + g x * f x| ≤ h*a) :
    SupLE d f a := by
  intro y hy
  obtain ⟨x,hx,hm⟩ := hd.compact.exists_isMaxOn ⟨y,hy⟩ (classical_cont hf).abs
  refine le_trans (show _ ≤ |f x| from hm hy) ?_
  by_cases hk : x ∈ K
  · exact hc _ hk hx
  have h₁ := Zoom.peak_product hd hx hf (fun _ hz => hm hz)
  have h₂ := hl _ hx hk
  have h₃ := abs_le.mp (he _ hx)
  rcases lt_trichotomy 0 (f x) with hu|hu|hu
  · rw [abs_of_pos hu]
    have hn := nonpos_of_mul_nonpos_right h₁ hu
    apply le_of_mul_le_mul_left _ hp
    linarith only [h₃.2,mul_le_mul_of_nonneg_right h₂ hu.le,
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg h) hn]
  · rwa [← hu,abs_zero]
  · rw [abs_of_neg hu]
    have hn := nonneg_of_mul_nonpos_right h₁ hu
    apply le_of_mul_le_mul_left _ hp
    linarith only [h₃.1,mul_le_mul_of_nonpos_right h₂ hu.le,
      mul_nonneg (sq_nonneg h) hn]

lemma budget (hp : 0 < h) (hs : h ≤ 1/2) (n : ℕ) :
    h^(n+5) + (h^2)⁻¹ * h^(n+4) ≤ h*h^n := by
  have h₁ := pow_le_pow_of_le_one hp.le (show h ≤ 1 by linarith) (show n+2 ≤ n+5 by omega)
  have h₂ : (h^2)⁻¹ * h^(n+4) = h^(n+2) := by
    rw [show n+4 = 2+(n+2) by omega,pow_add,inv_mul_cancel_left₀ (by positivity)]
  rw [h₂]
  refine (add_le_add_left h₁ _).trans ?_
  rw [pow_succ',pow_succ']
  linarith only [mul_le_mul_of_nonneg_right hs (show 0 ≤ h*h^n by positivity)]

lemma sharpen (hp : 0 < h) (hs : h ≤ 1/2) (hn : n ≤ k) : h^k ≤ h^n :=
  pow_le_pow_of_le_one hp.le (by linarith) hn


end Corner.PulseMatch
