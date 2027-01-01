module
public import Resonant.PulseBox.Time
public import Resonant.Mixed.Chain

@[expose] public noncomputable section
namespace Corner.PulseBox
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


def amps (σ X₀ : ι → ℝ) (i : ι) := (axis σ i,X₀ i)

def arg (B : Base N) (V : Family N) (W₀ : Past N) (p : Pulses N) (A₀ : Past N)
    (J : ℕ → ℕ) (K : ℝ) (i : ℕ) (j : ControlLine) (w : (ℝ × ℝ) × ℝ) :=
  (onLine B V W₀ p A₀ J i j w.1).input (p.H i^K) w.2

def whole (B : Base N) (V : Family N) (W₀ : Past N) (p : Pulses N) (A₀ : Past N)
    (J : ℕ → ℕ) (K : ℝ) (i : ℕ) (j : ControlLine) (w : (ℝ × ℝ) × ℝ) :=
  (onLine B V W₀ p A₀ J i j w.1).profile (p.H i^K) w.2

def answer (B : Base N) (V : Family N) (W₀ : Past N) (p : Pulses N) (A₀ : Past N)
    (J : ℕ → ℕ) (K : ℝ) (i : ℕ) (j : ControlLine) (w : (ℝ × ℝ) × ℝ) :=
  (onLine B V W₀ p A₀ J i j w.1).scalar (p.H i^K) w.2

def remainder (B : Base N) (V : Family N) (W₀ : Past N) (p : Pulses N) (A₀ : Past N)
    (J : ℕ → ℕ) (K : ℝ) (i : ℕ) (j : ControlLine) (w : (ℝ × ℝ) × ℝ) :=
  whole B V W₀ p A₀ J K i j w - w.2 • PulseTrack.wave B V W₀ p J i j w.1

namespace Sample
variable (s : Sample R B V W₀ p A₀ J γ K T I π₀ σ) (hv : Calibrated v)
  (hx : ∀ᶠ i in R.l, |X₀ i| < p.H (I i) ^ T)
include s hx

lemma amp_path (n : ℕ) : Path R (amps σ X₀) false n (fun _ w => w.2) := by
  have hc : Cost R false X₀ := by
    refine Cost.of_le (Rate.power R T) ?_
    filter_upwards [hx] with i hi
    rw [s.scale,Real.norm_eq_abs]
    exact hi.le
  exact Run.linear (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ)
    (((constant_bound s.time).prod (Cost.const R (0:ℝ))).prod hc)

lemma limit : Tendsto (fun i => arg B V W₀ p A₀ J K (I i) (π₀ i) (amps σ X₀ i))
    R.l (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ R.zero)
  filter_upwards [hx,s.ready] with i hi hs
  rw [s.scale]
  exact ((PulseWindow.valid hs.entry).2.2.size _ hi.le).le

include q₀ hv
lemma arguments (n : ℕ) :
    Path R (amps σ X₀) false n (fun i => arg B V W₀ p A₀ J K (I i) (π₀ i)) := by
  have hd := PulseTrack.scale s.scale σ n K
  have ho := (s.op q₀ hv n).fst (x := X₀)
  have hw := (s.vec q₀ hv n 0).base.fst (x := X₀)
  have he := (s.err q₀ hv n 0).base.fst (x := X₀)
  have hg := (hw.smul (s.amp_path hx n)).sub (ho.app he)
  have ht := (ho.smul (hd.1.fst.pow 4)).prod (hg.smul (hd.2.fst.pow 4))
  simp only [inv_pow] at ht
  exact ht

lemma profile (n : ℕ) :
    Path R (amps σ X₀) false n (fun i => whole B V W₀ p A₀ J K (I i) (π₀ i)) :=
  ((s.arguments q₀ hv hx n).map Quadratic.root_local.smooth
    (s.limit hx)).smul ((PulseTrack.scale s.scale σ n K).1.fst.pow 4)

lemma response (n : ℕ) :
    Path R (amps σ X₀) false n (fun i => answer B V W₀ p A₀ J K (I i) (π₀ i)) := by
  have hw := (s.vec q₀ hv n 0).base.fst (x := X₀)
  have he := (s.err q₀ hv n 0).base.fst (x := X₀)
  exact ((s.eig q₀ hv n).fst.mul (s.amp_path hx n)).add
    (hw.pairing (he.add ((s.profile q₀ hv hx n).pow 2)))
end Sample


end Corner.PulseBox
