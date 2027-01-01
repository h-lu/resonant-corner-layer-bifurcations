module
public import Resonant.PulseJets.Trace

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


/-- Align the control displacement with the first slot in FirstJet. -/
def switch : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)

def two (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    ℝ × ℝ × X →L[ℝ] (ℝ × ℝ) × X :=
  let a := ContinuousLinearMap.fst ℝ ℝ (ℝ × X)
  let z := ContinuousLinearMap.snd ℝ ℝ (ℝ × X)
  let t := (ContinuousLinearMap.fst ℝ ℝ X).comp z
  let x := (ContinuousLinearMap.snd ℝ ℝ X).comp z
  (t.prod a).prod x

def three (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    ℝ × (ℝ × ℝ) × X →L[ℝ] ((ℝ × ℝ) × ℝ) × X :=
  let a := ContinuousLinearMap.fst ℝ ℝ ((ℝ × ℝ) × X)
  let z := ContinuousLinearMap.snd ℝ ℝ ((ℝ × ℝ) × X)
  let w := (ContinuousLinearMap.fst ℝ (ℝ × ℝ) X).comp z
  let x := (ContinuousLinearMap.snd ℝ (ℝ × ℝ) X).comp z
  ((two ℝ).comp (a.prod w)).prod x

def fieldZ (B : Base N) (p : Pulses N) (A₀ : Past N) (i : ℕ) (j : ControlLine)
    (a : ℝ) (z : ℝ × E N) := coeffZ B p A₀ i j (z.1,a) z.2

def fieldE (B : Base N) (p : Pulses N) (A₀ : Past N) (i : ℕ) (j : ControlLine)
    (a : ℝ) (z : ℝ × E N) := resAt B p A₀ i j (z.1,a) z.2

def fieldB (B : Base N) (V : Family N) (W₀ : Past N) (p : Pulses N) (J : ℕ → ℕ)
    (i : ℕ) (j : ControlLine) (a t : ℝ) := eigen B V W₀ p J i j (t,a)

def fieldG (B : Base N) (V : Family N) (W₀ : Past N) (p : Pulses N) (A₀ : Past N)
    (J : ℕ → ℕ) (K : ℝ) (i : ℕ) (j : ControlLine) (a : ℝ) (z : ℝ × ℝ) :=
  PulseBox.answer B V W₀ p A₀ J K i j ((z.1,a),z.2)

def OnTime (R : Regime ι) (σ : ι → ℝ) (n : ℕ) (f : ι → ℝ → ℝ → ℝ) :=
  Path R (fun i => ((0:ℝ),σ i)) false n (fun i => Function.uncurry (f i))

def OnPair {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    (R : Regime ι) (σ : ι → ℝ) (x : ι → M) (n : ℕ) (f : ι → ℝ → ℝ × M → ℝ) :=
  Path R (fun i => ((0:ℝ),σ i,x i)) false n (fun i => Function.uncurry (f i))

def OnTriple (R : Regime ι) (σ X₀ : ι → ℝ) (ξ₀ : ι → E N) (n : ℕ)
    (f : ι → ℝ → (ℝ × ℝ) × E N → ℝ) :=
  Path R (fun i => ((0:ℝ),(σ i,X₀ i),ξ₀ i)) false n (fun i => Function.uncurry (f i))

structure Orders (B : Base N) (V : Family N) (W₀ : Past N) (p : Pulses N)
    (A₀ : Past N) (J : ℕ → ℕ) (γ K T pwr : ℝ) (R : Regime ι) (I : ι → ℕ)
    (π₀ : ι → ControlLine) (L₀ : (i : ι) → PulseReal.Bundle B V W₀ p A₀ J γ K T pwr (I i) (π₀ i))
    (σ X₀ : ι → ℝ) (ξ₀ : ι → E N) (n : ℕ) : Prop where
  z : OnPair R σ ξ₀ n (fun i => fieldZ B p A₀ (I i) (π₀ i))
  e : OnPair R σ ξ₀ n (fun i => fieldE B p A₀ (I i) (π₀ i))
  b : OnTime R σ n (fun i => fieldB B V W₀ p J (I i) (π₀ i))
  v : OnPair R σ ξ₀ n (fun i => (L₀ i).patch.mode)
  w : OnTriple R σ X₀ ξ₀ n (fun i => (L₀ i).patch.correction)
  g : OnPair R σ X₀ n (fun i => fieldG B V W₀ p A₀ J K (I i) (π₀ i))


end Corner.PulseJets
