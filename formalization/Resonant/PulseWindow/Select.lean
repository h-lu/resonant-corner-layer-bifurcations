module
public import Resonant.PulseWindow.Strip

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


def ValidAt (B : Base N) (V : Family N) (W₀ : Past N) (p : Pulses N)
    (A₀ : Past N) (J : ℕ → ℕ) (γ K T : ℝ) (i : ℕ) (j : ControlLine) (z : ℝ × ℝ) :=
  z ∈ region (p.H i) ∧ framed B V W₀ p J γ i j z ∧
    Suitable (onLine B V W₀ p A₀ J i j z) (p.H i) (p.H i ^ K) (p.H i ^ T)

def chartOpen (B : Base N) (V : Family N) (W₀ : Past N) (p : Pulses N)
    (A₀ : Past N) (J : ℕ → ℕ) (γ K T : ℝ) (i : ℕ) (j : ControlLine) :
    Opens (ℝ × ℝ) :=
  ⟨interior {z | ValidAt B V W₀ p A₀ J γ K T i j z},isOpen_interior⟩

structure Ready (B : Base N) (V : Family N) (W₀ : Past N) (p : Pulses N)
    (A₀ : Past N) (J : ℕ → ℕ) (γ K T : ℝ) (i : ℕ) (j : ControlLine) (t : ℝ) : Prop where
  band : PulseInput.Band B V (p.H i)
  entry : (t,(0:ℝ)) ∈ chartOpen B V W₀ p A₀ J γ K T i j
  stable : Mixed.Stable (centerOp (physicalPot B V W₀ p i j (t,0))
    (PulseTrack.freq B V W₀ p J i j (t,0)) (PulseTrack.wave B V W₀ p J i j (t,0)))

lemma valid {i : ℕ} (h : ξ ∈ chartOpen B V W₀ p A₀ J γ K T i j₀) :
    ValidAt B V W₀ p A₀ J γ K T i j₀ ξ := interior_subset h

lemma frame_near (h : ξ ∈ chartOpen B V W₀ p A₀ J γ K T i j₀) :
    ∀ᶠ y in 𝓝 ξ, framed B V W₀ p J γ i j₀ y :=
  ((chartOpen B V W₀ p A₀ J γ K T i j₀).isOpen.eventually_mem h).mono fun _ hy =>
    (valid hy).2.1

include q₀
variable (hv : Calibrated v) (hu : Reference v B.d D U) (hγ : 0 < γ)
include hv hu hγ

lemma shape (hI : Tendsto I R.l atTop) (hH : ∀ i, R.h i = p.H (I i))
    (π₀ : ι → ControlLine) (ht : Cost R true σ) :
    ∀ᶠ K : ℝ in atTop, ∀ᶠ T : ℝ in atTop, ∀ᶠ i in R.l,
      Ready B V W₀ p A₀ J γ K T (I i) (π₀ i) (σ i) := by
  filter_upwards [suitable (bounds q₀ hv hI hH π₀ ht hu hγ)] with K hk
  filter_upwards [hk] with T hT
  filter_upwards [expand_iff.mp hT,near_frame q₀ hv hI hH π₀ ht,
    PulseTrack.stable q₀ hv hI hH π₀ ht,eventual_band q₀.baseline.ref.1 hH (flat_zero ht)]
    with i hi hf hs hb
  refine ⟨hb.1,mem_interior_iff_mem_nhds.mpr ?_,hs⟩
  filter_upwards [hi,hf,(region _).isOpen.eventually_mem hb.2] with z hz hg hr
  change Suitable _ (R.h i) (R.h i ^ K) (R.h i ^ T) at hz
  rw [hH] at hz
  exact ⟨hr,hg,hz⟩

theorem select :
    ∀ᶠ K : ℝ in atTop, ∀ᶠ T : ℝ in atTop, ∀ᶠ pwr : ℝ in atTop,
      ∀ᶠ i in atTop, ∀ j, ∀ t ∈ timeBox (p.H i) pwr,
        Ready B V W₀ p A₀ J γ K T i j t := by
  let S := indexed q₀.built.1 ControlLine
  have hI : Tendsto (fun w : (ℕ × ControlLine) × ℝ => w.1.1) (narrow S).l atTop :=
    (range_fst (centers q₀.built.1) (fun _ => (univ : Set ControlLine))).comp (shrink_fst S)
  filter_upwards [shape q₀ hv hu hγ hI (fun _ => rfl) (fun w => w.1.2) (narrow_var S)]
    with K hk
  filter_upwards [hk] with T hT
  filter_upwards [narrow_iff.mp hT] with pwr hp
  filter_upwards [indexed_iff.mp (boxes_iff.mp hp)] with i hi j t ht
  exact hi j t (abs_le.mpr ht)


end Corner.PulseWindow
