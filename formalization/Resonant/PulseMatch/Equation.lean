module
public import Resonant.PulseMatch.Maximum
public import Resonant.PulseReal.Background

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


def defect (p : Pulses N) (d : Data N) (A₀ : Past N) (R₁ : Refs N) (D : Set (E N))
    (i : ℕ) (h : ℝ) (r : Controls) (x : E N) :=
  h * (Corner.residual (p.dataAt d r) (Corner.adjusted p d A₀ i r) h x -
    Corner.residual (p.dataAt d r) (R₁ (p.dataAt d r) D) h x)

lemma equation (hh : 0 < h) (hf : ContDiffAt ℝ 2 (F h) x)
    (hg : ContDiffAt ℝ 2 (G h) x) :
    -h^2 * Lap (F h - G h) x + (Z d F h x + Z d G h x)/2 * (F h - G h) x =
    h * (Corner.residual d F h x - Corner.residual d G h x) := by
  have hl : Lap (F h - G h) x = Lap (F h) x - Lap (G h) x := hf.laplacian_sub hg
  rw [hl,Pi.sub_apply,Z,Z,Corner.residual,Corner.residual,Corner.F,Corner.F]
  field_simp
  ring

def Regular (p : Pulses N) (d : Data N) (R₁ : Refs N) (D : Set (E N)) (h : ℝ) :=
  ∀ j : ControlLine, ∀ t ∈ Ioo (-1:ℝ) 1,
    RegularReferenceAt d (R₁ (p.dataAt d (alongControl j t)) D) h ∧
      ∀ x ∈ d.closed, ContDiffAt ℝ ∞
        (fun z : (ℝ × ℝ) × E N => R₁ (p.dataAt d (alongControl j z.1.1)) D z.1.2 z.2)
        ((t,h),x)

lemma regular (c₁ : Setting v d p R₁ W₁) (ht : Terms p) (hl : Label d D) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), Regular p d R₁ D h := by
  filter_upwards [c₁.common] with h he j t ht'
  have hr := (he _ (subset_wide p d ⟨_,j.1.2,rfl⟩) D hl).2 _ ⟨_,j.2.2,rfl⟩ _ ht'
  have h₁ := hr.1
  have h₂ := hr.2.1
  simp only [alongControl,ht.line d j.1.2 j.2.2]
  exact ⟨h₁,h₂⟩

include q₀

lemma physical (hr : ρ < B.d.r₀) (hb : h ∈ grid p.H i) (he : Regular p B.d R₁ D h)
    (j : ControlLine) (ht : t ∈ Ioo (-1:ℝ) 1) :
    ClassicalField B.d (gap p B.d A₀ R₁ D i h (alongControl j t)) ∧
      ∀ x ∈ B.d.closed, -h^2 * Lap (gap p B.d A₀ R₁ D i h (alongControl j t)) x +
        secant p B.d A₀ R₁ D i h (alongControl j t) x * gap p B.d A₀ R₁ D i h (alongControl j t) x =
        defect p B.d A₀ R₁ D i h (alongControl j t) x := by
  have hF := PulseReal.adjusted_reg q₀ hr j t hb
  have hG := (he j _ ht).1
  have hf : ClassicalField B.d (Corner.adjusted p B.d A₀ i (alongControl j t) h) :=
    ⟨fun x hx => (regular_space hF x hx).of_le (by simp),hF.1⟩
  have hg : ClassicalField B.d (R₁ (p.dataAt B.d (alongControl j t)) D h) :=
    ⟨fun x hx => (regular_space hG x hx).of_le (by simp),hG.1⟩
  exact ⟨sub_classical hf hg,fun x hx => equation (d := p.dataAt B.d (alongControl j t))
    (F := Corner.adjusted p B.d A₀ i (alongControl j t))
    (G := R₁ (p.dataAt B.d (alongControl j t)) D)
    (grid_pos q₀.built.1 hb) (hf.1 x hx) (hg.1 x hx)⟩


end Corner.PulseMatch
