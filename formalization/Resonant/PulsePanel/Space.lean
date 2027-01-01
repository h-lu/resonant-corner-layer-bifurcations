module
public import Resonant.PulsePanel.Regular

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


variable (hb : PulseInput.Band B V (p.H i))
include q₀ hb

lemma coeff (j : ControlLine) (K T : ℝ) (k : ℕ) :
    Panel (chartOpen B V W₀ p A₀ J γ K T i j) B k
      (fun t => 1-physicalPot B V W₀ p i j t) := by
  have he : Lift B (chartOpen B V W₀ p A₀ J γ K T i j)
      (fun z => scalarPot B.d (PulseTrack.coeff V W₀ i j z) (momentH (p.H i) z))
      (physicalPot B V W₀ p i j) := by
    intro z hz
    have hr := (PulseWindow.valid hz).1
    rw [pot_eq q₀ hb j hr]
    exact pot_lift q₀ hb j z hr
  have hs : Smooth B.d.closed (fun _ => 1) := fun _ _ => contDiffAt_const
  exact ((ParamTrace.constant hs).sub he).panel k

lemma vec (j : ControlLine) (K T : ℝ) (k : ℕ) :
    Panel (chartOpen B V W₀ p A₀ J γ K T i j) B k (PulseTrack.wave B V W₀ p J i j) := by
  induction k with
  | zero => exact fun _ hz => (vec_reg q₀ hb hz).contDiffWithinAt
  | succ k ih =>
    have hs : ContDiffOn ℝ ∞ (PulseTrack.freq B V W₀ p J i j)
        (chartOpen B V W₀ p A₀ J γ K T i j : Set (ℝ × ℝ)) :=
      fun _ hz => (PulseTrack.smooth q₀ hb j (PulseWindow.valid hz).1
        (frame_near hz)).1.contDiffWithinAt
    apply (((coeff q₀ hb j K T k).mul ih).add (ih.smul hs)).S.congr
    intro t ht
    exact (PulseWindow.valid ht).2.1.unit.fixed.symm

lemma err (j : ControlLine) (K T : ℝ) (k : ℕ) :
    Panel (chartOpen B V W₀ p A₀ J γ K T i j) B k (physicalErr B p A₀ i j) :=
  (covers (err_lift q₀ hb j) (fun _ hz => (PulseWindow.valid hz).1)).panel k

theorem graph (j : ControlLine) (K T : ℝ) (k : ℕ) :
    Panel (graphOpen B V W₀ p A₀ J γ K T i j) B k (PulseBox.whole B V W₀ p A₀ J K i j) := by
  let O := graphOpen B V W₀ p A₀ J γ K T i j
  have ht : MapsTo Prod.fst (O : Set ((ℝ × ℝ) × ℝ)) (chartOpen B V W₀ p A₀ J γ K T i j) :=
    fun _ h => h.1
  have hx : ContDiffOn ℝ ∞ (fun z : (ℝ × ℝ) × ℝ => ((momentH (p.H i) z.1)^2)⁻¹)
      (O : Set ((ℝ × ℝ) × ℝ)) :=
    fun z hz => (((time_reg _).contDiffAt.comp z contDiffAt_fst).pow 2 |>.inv
      (pow_ne_zero _ (PulseInput.positive hb (PulseWindow.valid hz.1).1).ne')).contDiffWithinAt
  induction k with
  | zero => exact fun _ hz => (graph_reg q₀ hb hz).1.contDiffWithinAt
  | succ k ih =>
    have hr : ContDiffOn ℝ ∞ (PulseBox.answer B V W₀ p A₀ J K i j) (O : Set ((ℝ × ℝ) × ℝ)) :=
      fun _ hz => (graph_reg q₀ hb hz).2.contDiffWithinAt
    have hv := (pull (vec q₀ hb j K T k) contDiffOn_fst ht).smul hr
    have he := pull (err q₀ hb j K T k) contDiffOn_fst ht
    have hp := pull (coeff q₀ hb j K T k) contDiffOn_fst ht
    refine (((hp.mul ih).add ((hv.sub (he.add (ih.mul ih))).smul hx)).S).congr ?_
    intro z hz
    have hh := PulseBox.force hz
    rw [Forced,sq (PulseBox.whole ..)] at hh
    exact hh.symm


end Corner.PulsePanel
