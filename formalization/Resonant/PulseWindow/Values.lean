module
public import Resonant.PulseWindow.Germs

@[expose] public noncomputable section
namespace Corner.PulseWindow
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


/-- The continuous-space inputs at one time, independent of the choice
of control line through that point. -/
structure Values (B : Base N) where
  op : Operator B
  vec : X B
  err : X B
  eig : ℝ

def atTime (B : Base N) (V : Family N) (W₀ : Past N) (p : Pulses N) (A₀ : Past N)
    (J : ℕ → ℕ) (i : ℕ) (r : Controls) (t : ℝ) : Values B :=
  let F := base V W₀ i r
  let h := timeH (p.H i) t
  ⟨op B F (J i) h,vector B F (J i) h,errD B (p.dataAt B.d r)
    (Corner.adjusted p B.d A₀ i r) (p.H i) t,level B F (J i) h⟩

def onLine (B : Base N) (V : Family N) (W₀ : Past N) (p : Pulses N) (A₀ : Past N)
    (J : ℕ → ℕ) (i : ℕ) (j : ControlLine) (z : ℝ × ℝ) :=
  atTime B V W₀ p A₀ J i (alongControl j z.2) z.1

namespace Values
variable (d : Values B)

def mass := Isolate.moment d.vec
def test := pair B d.vec
def param (δ : ℝ) := ScalarModel.scaled δ d.mass d.eig d.op d.vec d.err d.test
def span (δ : ℝ) := d.mass * δ^5
def input (δ x : ℝ) := Quadratic.input (δ^4) d.op (drive d.op d.vec d.err x)
def profile (δ x : ℝ) := RankOne.wave (δ^4) d.op d.vec d.err x
def scalar (δ x : ℝ) := RankOne.scalar d.eig d.vec d.err (d.profile δ x) x
def height (δ x : ℝ) := d.mass * d.scalar δ x
def valid (δ x : ℝ) := Quadratic.Good (δ^4) d.op (drive d.op d.vec d.err x)
def tested (δ r : ℝ) := (ScalarModel.form (X B)).Strip (d.param δ) (δ^5) (d.span δ)
  r (d.height δ)

lemma height_eq (hd : 0 < δ₀) (hm : 0 < d.mass)
    (hw : let w := (d.param δ₀,r/δ₀^5)
          ScalarModel.W w = w.2 • ScalarModel.vec w.1 +
            ScalarModel.δ w.1^3 • ScalarModel.Z w) :
    d.height δ₀ r = d.span δ₀ ^ 2 * ScalarModel.f (d.param δ₀,r/δ₀^5) := by
  have hv : pair B d.vec (d.vec ^ 2) = d.mass := by rw [sq]; rfl
  exact ScalarModel.scaled_height (T := d.op) (e := d.err) (b := d.eig) (x := r)
    hd.ne' hm.ne' hv hw

end Values

variable {G₀ : ι → Values B}

def Bounded (R : Regime ι) (G₀ : ι → Values B) :=
  ScalarModel.Bounds R (fun i => (G₀ i).mass) (fun i => (G₀ i).eig)
    (fun i => (G₀ i).op) (fun i => (G₀ i).vec) (fun i => (G₀ i).err)
    (fun i => (G₀ i).test)

def Rated (R : Regime ι) (G₀ : ι → Values B) (K : ℝ) :=
  Morse.Rates R (ScalarModel.form (X B)) (fun i => (G₀ i).param (R.h i ^ K))
    (fun i => (R.h i ^ K)^5) (fun i => (G₀ i).span (R.h i ^ K))

theorem rates (hb : Bounded R G₀) : ∀ᶠ K : ℝ in atTop, Rated R G₀ K := by
  unfold Bounded at hb
  filter_upwards [hb.shrinks] with K hk
  exact hb.rates (R.pos.mono fun _ hi => Real.rpow_pos_of_pos hi K)
    (Cost.power R K) (inv_power R K) hk

lemma tests (hb : Bounded R G₀) (hr : Rated R G₀ K) :
    ∀ᶠ T : ℝ in atTop, ∀ᶠ i in R.l, (G₀ i).tested (R.h i ^ K) (R.h i ^ T) := by
  unfold Bounded at hb
  refine Morse.Rates.strips hr ScalarModel.f_reg ScalarModel.f_axis
    (g := fun i => (G₀ i).height (R.h i ^ K)) ?_
  filter_upwards [(Morse.Rates.direct_zero hr).eventually ScalarModel.W_split,
    (shrink_fst R).eventually hb.positive,(shrink_fst R).eventually R.pos] with w hw hm hp
  exact (G₀ w.1).height_eq (Real.rpow_pos_of_pos hp K) hm hw


end Corner.PulseWindow
