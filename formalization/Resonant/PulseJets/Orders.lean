module
public import Resonant.PulseJets.Permutation

@[expose] public noncomputable section
namespace Corner.PulseJets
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
open PulseCoeff Up ParamTrace
variable {O : Opens (ℝ × ℝ)} {E₀ : ℝ × ℝ → Field N} {Z₀ : ℝ × ℝ → X B}
  {l : ℕ} {j₀ : ControlLine} {σ : ι → ℝ} {π₀ : ι → ControlLine}
variable (q₀ : PulseCoeff.Selected B v D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀ J)
open PulseInput
variable {Z Z' f₀' g₀' : ι → X B} {γ₀ : ℝ} {flat : Bool}

open PulseTrack Corner.Germ
variable {δ₀ : ℝ} {ξ : ℝ × ℝ}

variable {X₀ : ι → ℝ}

open PulseWindow
variable {w₀ : (ℝ × ℝ) × ℝ}

open PulseBox
variable {s₁ : ℝ × ℝ} {u₀ : (ℝ × ℝ) × ℝ}

open PulsePanel
variable {W₁ : ℝ × ℝ → Field N} {Φ₀ : Family N}

variable {D₀ : Values B} {Z₂ : ℝ → Values B} {G₂ : Sections N} {η₀ : Field N}

open PulseReal FirstTrace
variable {ξ₀ : ι → E N}
  {L₀ : (x : ι) → PulseReal.Bundle B V W₀ p A₀ J γ K T pwr (I x) (π₀ x)}


def InBox (h pwr T : ℝ) (t x : ℝ) (B : Base N) (y : E N) :=
  t ∈ timeBox h pwr ∧ x ∈ timeBox h (T+1) ∧ y ∈ B.d.closed

variable (hv : Calibrated v) (hI : Tendsto I R.l atTop) (hH : ∀ i, R.h i = p.H (I i))
    (ht : Tendsto σ R.l (𝓝 0))
    (L₀ : (x : ι) → PulseReal.Bundle B V W₀ p A₀ J γ K T pwr (I x) (π₀ x))
    (hx : ∀ᶠ i in R.l, InBox (p.H (I i)) pwr T (σ i) (X₀ i) B (ξ₀ i))
include q₀ hv hI hH ht hx

theorem orders (n : ℕ) :
    Orders B V W₀ p A₀ J γ K T pwr R I π₀ L₀ σ X₀ ξ₀ n := by
  have hs : PulseBox.Sample R B V W₀ p A₀ J γ K T I π₀ σ :=
    ⟨hI,hH,ht,hx.mono fun i hi => (L₀ i).ready _ hi.1⟩
  have hy := hx.mono fun _ hi => hi.2.2
  have ha : ∀ᶠ i in R.l, |X₀ i| < p.H (I i) ^ T :=
    hx.mono fun i hi => inside (L₀ i).patch.small hi.2.1
  have hreg (i : ι) (hi : InBox (p.H (I i)) pwr T (σ i) (X₀ i) B (ξ₀ i)) :
      axis σ i ∈ region (p.H (I i)) :=
    (PulseWindow.valid ((L₀ i).ready _ hi.1).entry).1
  have hc := (Run.clock ht n).fst (x := fun _ => (0:ℝ))
  simp only [hH] at hc
  have hz := trace_path (L := fun i => region (p.H (I i)))
    (f := fun i => coeffZ B p A₀ (I i) (π₀ i))
    (hx.mono fun i hi => ⟨hreg i hi,lift_Z q₀ (L₀ i).patch.band (π₀ i)⟩)
    ((hs.pot q₀ hv n n).smul (hc.pow 2)) hy
  have he := trace_path (L := fun i => region (p.H (I i)))
    (f := fun i => resAt B p A₀ (I i) (π₀ i))
    (hx.mono fun i hi => ⟨hreg i hi,err_lift q₀ (L₀ i).patch.band (π₀ i)⟩)
    (hs.err q₀ hv n n) hy
  have hh := trace_path (y := axis σ) (L := fun i => (L₀ i).patch.P) (f := fun i => (L₀ i).patch.φ)
    (hx.mono fun i hi => ⟨(L₀ i).patch.left ⟨hi.1,rfl⟩,(L₀ i).patch.vec⟩)
    (hs.vec q₀ hv n n) hy
  have hw := trace_path (y := amps σ X₀) (L := fun i => regionQ (L₀ i).patch)
    (f := fun i => corr (L₀ i).patch) (hx.mono fun i hi =>
      ⟨⟨(L₀ i).patch.right ⟨⟨hi.1,rfl⟩,hi.2.1⟩,(L₀ i).patch.left ⟨hi.1,rfl⟩⟩,
        lift_corr (L₀ i).patch⟩) (hs.correct q₀ hv ha n n) hy
  let y := fun i => ((0:ℝ),σ i,ξ₀ i)
  exact ⟨Run.pre (σ := y) (two _) hz,Run.pre (σ := y) (two _) he,
    Run.pre (σ := fun i => ((0:ℝ),σ i)) switch (hs.eig q₀ hv n),Run.pre (σ := y) (two _) hh,
    Run.pre (σ := fun i => ((0:ℝ),(σ i,X₀ i),ξ₀ i)) (three _) hw,
    Run.pre (σ := fun i => ((0:ℝ),σ i,X₀ i)) (two _) (hs.response q₀ hv ha n)⟩


end Corner.PulseJets
