module
public import Resonant.PulseMatch.Pulse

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
variable (c₀ : Setting v B.d p R₁ W₁)


include q₀ c₀

lemma other_small (n : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x ∈ B.d.closed,
      Bound (fun r => Corner.residual (p.dataAt B.d r) (R₁ (p.dataAt B.d r) D) h x)
        (h^n) := by
  obtain ⟨C,hC,hb⟩ := c₀.residual 0 0 ((n:ℝ)+1) (by positivity)
  filter_upwards [hb,on_power hC n,eventually_mem_nhdsWithin] with h hi he hp x hx
  apply Bound.mono _ (he _ (center_mem hp))
  apply read (G := fun e => Corner.residual e (R₁ e D) h) q₀.terms hx
  intro r hr
  have ht := hi _ (subset_wide p B.d ⟨r,hr,rfl⟩) D q₀.label x hx
  simp only [logD,iteratedDeriv_zero,Real.exp_zero,mul_one,norm_iteratedFDeriv_zero,
    Real.norm_eq_abs] at ht
  exact ht

theorem forcing (hv : Calibrated v) (hu : Reference v B.d D U) (hγ : 0 < γ) (n : ℕ) :
    ∀ᶠ i in atTop, ∀ h ∈ grid p.H i, ∀ x ∈ B.d.closed,
      Bound (fun r => defect p B.d A₀ R₁ D i h r x) (h^n) := by
  have hh := q₀.built.1
  filter_upwards [adjusted_small q₀ hv hu hγ n,grid_soon hh (other_small q₀ c₀ n),
    grid_soon hh (Ioo_mem_nhdsGT (show (0:ℝ) < 1/2 by norm_num))]
    with i hi he hs h ht x hx
  refine (scale ((hi _ ht x hx).sub (he _ ht x hx)) h).mono ?_
  have hp := grid_pos hh ht
  rw [abs_of_pos hp,← two_mul,← mul_assoc]
  exact mul_le_of_le_one_left (pow_nonneg hp.le _) (by linarith [(hs _ ht).2])


end Corner.PulseMatch
