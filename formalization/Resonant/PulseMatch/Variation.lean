module
public import Resonant.PulseMatch.Inside
public import Resonant.FirstTrace.Transfer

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


lemma tensor_deriv (hf : FieldVariation d d.closed F f) (hx : x ∈ d.closed) (u : Fin k → E N) :
    HasDerivAt (fun t => iteratedFDeriv ℝ k (F t) x u)
      (iteratedFDeriv ℝ k f x u) 0 :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => E N) ℝ u).hasFDerivAt.comp_hasDerivAt
    0 ((hf.2.2.2.1 k).1 x hx)

lemma lap_deriv (hf : FieldVariation d d.closed F f) (hx : x ∈ d.closed) :
    HasDerivAt (fun t => Lap (F t) x) (Lap f x) 0 := by
  let E₀ := EuclideanSpace.basisFun (Fin N) ℝ
  simp only [Lap,InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ E₀]
  exact HasDerivAt.fun_sum (fun i _ => tensor_deriv hf hx ![E₀ i,E₀ i])

lemma variation_classical (hf : FieldVariation d d.closed F f)
    (hn : ∀ᶠ t in 𝓝 (0:ℝ), Neumann d (F t)) : ClassicalField d f := by
  refine ⟨fun x hx => (hf.1 x hx).of_le (by simp),?_⟩
  intro x hx v hv
  have h := tensor_deriv hf (show x ∈ d.closed from frontier_subset_closure hx)
    (fun _ : Fin 1 => v)
  simp only [iteratedFDeriv_one_apply] at h
  exact h.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
    (hn.mono fun _ he => he x hx v hv))

lemma linearize {Q P : Family N} {w z : ℝ}
    (hf : FieldVariation d d.closed F f) (hx : x ∈ d.closed)
    (hq : HasDerivAt (fun t => Q t x) w 0) (hp : HasDerivAt (fun t => P t x) z 0)
    (he : ∀ᶠ t in 𝓝 (0:ℝ), -h^2 * Lap (F t) x + Q t x * F t x = P t x) :
    -h^2 * Lap f x + Q 0 x * f x = z - w * F 0 x := by
  have hl := ((lap_deriv hf hx).const_mul (-(h^2))).add (hq.mul (hf.2.1.1 x hx))
  have hi := hl.unique (hp.congr_of_eventuallyEq he)
  linarith


end Corner.PulseMatch
