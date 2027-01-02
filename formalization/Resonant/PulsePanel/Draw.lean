module
public import Resonant.PulsePanel.Choose

@[expose] public noncomputable section
namespace Corner.PulsePanel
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
variable {P₀ : Patch B V W₀ p A₀ J γ K T pwr i j₀}
  {W₁ : ℝ × ℝ → Field N} {Φ₀ : Family N}


def out (d : Values B) (δ : ℝ) :=
  (ScalarModel.form (X B)).out (d.param δ) (δ^5) (d.span δ)
def back (d : Values B) (δ : ℝ) :=
  (ScalarModel.form (X B)).back (d.param δ) (δ^5) (d.span δ)
def bottom (d : Values B) (δ : ℝ) :=
  (ScalarModel.form (X B)).bottom (d.param δ) (d.span δ)

def draw (U : Family N) (h δ : ℝ) (D : ℝ → Values B) (G : Sections N) : RealChart N :=
  ⟨fun t => (D t).eig,G.1,fun t x => G.2 (t,x) - x • G.1 t,fun t => (D t).scalar δ,
    fun t => out (D t) δ,fun t => bottom (D t) δ,
    fun t y => lift U (timeH h t) (G.2 (t,back (D t) δ y))⟩

lemma draw_w (U : Family N) (h δ : ℝ) (D : ℝ → Values B) (G : Sections N) (t x : ℝ) :
    (draw U h δ D G).w t x = G.2 (t,x) := add_sub_cancel ..

def real (B : Base N) (V : Family N) (W₀ : Past N) (p : Pulses N)
    (A₀ : Past N) (J : ℕ → ℕ) (K T pwr : ℝ) (i : ℕ) (r : Controls) :=
  draw (Corner.adjusted p B.d A₀ i r) (p.H i) (p.H i ^ K) (atTime B V W₀ p A₀ J i r)
    (chosen B V W₀ p A₀ J K T pwr i r)

/-- Only the underlying real chart is consumed in the real construction.
The spectral outputs are constructed by the subsequent continuation. -/
def initial (B : Base N) (V : Family N) (W₀ : Past N) (p : Pulses N)
    (A₀ : Past N) (J : ℕ → ℕ) (K T pwr : ℝ) (i : ℕ) (r : Controls) : ScalarChart N :=
  ⟨real B V W₀ p A₀ J K T pwr i r,0,0⟩

lemma Around.vec (ha : Around P₀ a) (ht : t ∈ timeBox (p.H i) pwr) :
    let U := real B V W₀ p A₀ J K T pwr i (alongControl j₀ a)
    Same B.d (U.ψ t) (P₀.φ (t,a)) ∧
      ∀ y ∈ B.d.closed, ContDiffAt ℝ ∞ (Function.uncurry U.ψ) (t,y) :=
  ⟨Realizes.eq (ha.selected t ht).1 (P₀.vec _ (ha.1 t ht)).1,(ha.selected t ht).2.1⟩

lemma Around.whole (ha : Around P₀ a) (ht : t ∈ timeBox (p.H i) pwr)
    (hx : r ∈ timeBox (p.H i) (T+1)) :
    let U := real B V W₀ p A₀ J K T pwr i (alongControl j₀ a)
    Same B.d (U.w t r) (P₀.ψ ((t,a),r)) ∧
      ∀ y ∈ B.d.closed, ContDiffAt ℝ ∞
        (fun z : (ℝ × ℝ) × E N => U.w z.1.1 z.1.2 z.2) ((t,r),y) := by
  simp only [real,draw_w]
  have hg := ((ha.selected t ht).2.2 r hx).self_of_nhds
  exact ⟨Realizes.eq hg.1 (P₀.whole _ (ha.2 t ht r hx)).1,hg.2⟩


end Corner.PulsePanel
