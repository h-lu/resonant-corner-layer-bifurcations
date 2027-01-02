module
public import Resonant.PulseMatch.Source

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

theorem estimate (hv : Calibrated v) (hu : Reference v B.d D U) (hγ : 0 < γ)
    (hr : ρ < B.d.r₀) (n : ℕ) :
    ∀ᶠ i in atTop, ∀ h ∈ grid p.H i, Estimate B.d (coreTube B.d D h) h
      (gap p B.d A₀ R₁ D i h) (secant p B.d A₀ R₁ D i h) (defect p B.d A₀ R₁ D i h) n := by
  have hh := q₀.built.1
  obtain ⟨c,hc,hp⟩ := positive q₀ c₀ hv
  filter_upwards [inside q₀ c₀ hv hr (n+5),hp,coefficient q₀ c₀,forcing q₀ c₀ hv hu hγ (n+5),
    grid_soon hh (regular c₀ q₀.terms q₀.label),grid_soon hh q₀.baseline.ref.1,
    grid_soon hh (Ioo_mem_nhdsGT (show (0:ℝ) < 1/2 by norm_num)),
    grid_soon hh (Ioo_mem_nhdsGT hc)] with i hi hl ha hb he hw hs ht h hm
  have hj := he _ hm
  have hI : Ioo (-1:ℝ) 1 ∈ 𝓝 (0:ℝ) := Ioo_mem_nhds (by norm_num) one_pos
  refine ⟨grid_pos hh hm,(hs h hm).2.le,?_,?_,hi h hm,
    fun r h₀ x hx ho => (ht _ hm).2.le.trans (hl _ hm _ h₀ x hx ho),ha h hm,hb h hm,?_⟩
  · intro r h₀
    have h := physical q₀ hr hm hj (⟨r,h₀⟩,⟨r,h₀⟩) (mem_of_mem_nhds hI)
    simpa only [alongControl,move_zero] using h.1
  · intro r u h₀ h₁
    let j : ControlLine := (⟨r,h₀⟩,⟨u,h₁⟩)
    have hz : Smooth B.d.closed (V h) := regular_space (d := B.d) (U := V) (hw _ hm)
    exact ⟨⟨_,(extension q₀ hz hm hj j).variation B.ok⟩,
      Filter.eventually_of_mem hI fun _ h => (physical q₀ hr hm hj j h).1.2⟩
  · intro r u h₀ h₁
    exact Filter.eventually_of_mem hI fun _ h => (physical q₀ hr hm hj (⟨r,h₀⟩,⟨u,h₁⟩) h).2

theorem flat (hv : Calibrated v) (hu : Reference v B.d D U) (hγ : 0 < γ)
    (hr : ρ < B.d.r₀) (n : ℕ) :
    ∀ᶠ i in atTop, ∀ h ∈ grid p.H i, ∀ x ∈ B.d.closed,
      Bound (fun r => gap p B.d A₀ R₁ D i h r x) (h^n) := by
  filter_upwards [estimate q₀ c₀ hv hu hγ hr n] with i hi h hm x hx
  exact (hi h hm).bound B.ok hx


end Corner.PulseMatch
