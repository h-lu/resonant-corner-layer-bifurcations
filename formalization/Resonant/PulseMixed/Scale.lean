module
public import Resonant.PulseMatch.Flat

@[expose] public noncomputable section
namespace Corner.PulseMixed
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
variable (c₀ : PulseMatch.Setting v B.d p R₁ W₁)

open PulseMatch
variable {G₀ G₁ : ℕ → ℝ → Controls → Field N} {m₀ : ℕ}


lemma first_scale {X Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {D : Set X} {G : ℝ → X → Y} {f : X → Y} (hf : UniformFirst D G f) (a : ℝ) :
    UniformFirst D (fun t => a • G t) (a • f) := by
  apply Directional.of_remainder
  intro ε hε
  have hp : 0 < |a|+1 := by positivity
  filter_upwards [hf.2 _ (div_pos hε hp)] with t ht x hx
  simp only [Pi.smul_apply,smul_comm t a,← smul_sub,norm_smul,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (ht x hx) (abs_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by rw [← mul_div_assoc,div_le_iff₀ hp]; nlinarith)
    (abs_nonneg _)

lemma variation_scale (hd : Geometry d) (hf : FieldVariation d d.closed F f) (a : ℝ) :
    FieldVariation d d.closed (fun t => a • F t) (a • f) := by
  refine ⟨fun x hx => contDiffAt_const.smul (hf.1 x hx),first_scale hf.2.1 a,
    hf.2.2.1.mono fun t ht x hx => contDiffAt_const.smul (ht x hx),?_,
    fun he => (strict_closure hd he).elim⟩
  intro k
  apply Directional.of_remainder
  intro ε hε
  filter_upwards [hf.2.2.1,(first_scale (hf.2.2.2.1 k) a).2 ε hε] with t ht he x hx
  rw [iteratedFDeriv_const_smul_apply ((ht _ hx).of_le (by simp)),
    iteratedFDeriv_const_smul_apply ((hf.2.2.1.self_of_nhds _ hx).of_le (by simp)),
    iteratedFDeriv_const_smul_apply ((hf.1 _ hx).of_le (by simp))]
  exact he _ hx

lemma square_scale (hd : Geometry d) (hp : SquareJet d P k b) (a : ℝ) :
    SquareJet d (a • P) k (|a| * b) := by
  have hc {f : Field N} (hf : Smooth d.closed f)
      (h : ∀ x ∈ d.closed, ‖iteratedFDeriv ℝ k f x‖ ≤ b) :
      ∀ x ∈ d.closed, ‖iteratedFDeriv ℝ k (a • f) x‖ ≤ |a| * b := by
    intro x hx
    rw [iteratedFDeriv_const_smul_apply ((hf _ hx).of_le (by simp)),norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (h _ hx) (abs_nonneg _)
  intro r hr
  obtain ⟨hs,hw,hv⟩ := hp r hr
  refine ⟨fun x hx => (contDiffAt_const (c := a)).smul (hs x hx),hc hs hw,fun u hu => ?_⟩
  obtain ⟨f,hf,he⟩ := hv u hu
  exact ⟨_,variation_scale hd hf a,hc hf.1 he⟩

lemma frozen (hd : Geometry d) (hf : Smooth d.closed f) (ha : 0 ≤ a)
    (hb : ∀ x ∈ d.closed, ‖iteratedFDeriv ℝ k f x‖ ≤ a) :
    SquareJet d (fun _ => f) k a := by
  have hv := variation_mul hd hf (hasDerivAt_const (0:ℝ) (1:ℝ))
  simp only [one_smul,zero_smul] at hv
  exact fun _ _ => ⟨hf,hb,fun _ _ => ⟨0,hv,fun _ _ => by simpa using ha⟩⟩


end Corner.PulseMixed
