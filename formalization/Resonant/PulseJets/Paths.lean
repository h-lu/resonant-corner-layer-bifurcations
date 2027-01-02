module
public import Resonant.PulseJets.Tiny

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


variable (hv : Calibrated v) (hu : Reference v B.d D U) (hγ : 0 < γ)
  (hr : ρ < B.d.r₀) (hp : 0 < pwr) (hb : Supported B V W₀ p A₀ J γ K T pwr)
include q₀ hb

lemma smooth_frame :
    PulseFlow.SmoothFrame B (indexed q₀.built.1 ControlLine)
      (PulseFlow.track B p A₀ (initial B V W₀ p A₀ J K T pwr)) pwr := by
  apply FirstTrace.frame
  apply indexed_iff.mpr
  filter_upwards [hb] with i hi j
  obtain ⟨b⟩ := hi j
  exact ⟨_,b.patch.mode_ext⟩

include hv hu hγ hp

theorem small (k : ℝ) :
    ∀ᶠ i in atTop, ∀ j, RealSmall B.d.Ω (p.H i) pwr
      (pulsePath p B.d A₀ (initial B V W₀ p A₀ J K T pwr) i j) (p.H i ^ k) := by
  let S := indexed q₀.built.1 ControlLine
  let R := during S pwr
  let ind : (ℕ × ControlLine) × ℝ → ℕ := fun z => z.1.1
  let line : (ℕ × ControlLine) × ℝ → ControlLine := fun z => z.1.2
  have hi : Tendsto ind R.l atTop := (range_fst (centers q₀.built.1)
    (fun _ => (univ : Set ControlLine))).comp (range_fst S (times S pwr))
  have hs : PulseBox.Sample R B V W₀ p A₀ J γ K T ind line Prod.snd := by
    refine ⟨hi,fun _ => rfl,times_small S hp,over_iff.mpr (indexed_iff.mpr ?_)⟩
    filter_upwards [hb] with i hi j t ht
    obtain ⟨b⟩ := hi j
    exact b.ready _ ht
  obtain ⟨hw,ht⟩ := hs.tiny q₀ hv hu hγ
  have he := error_flat q₀ hv hi hs.scale hs.time line hu hγ
  have he' := indexed_iff.mp (over_iff.mp ((he k).and ((hw k).and (ht k))))
  filter_upwards [hb,he',PulsePrep.flat_mass q₀.built.1 k] with i hi hj hk j
  obtain ⟨b⟩ := hi j
  exact tiny q₀ b hk (hj j)

include hr
theorem charts :
    Corner.Complement.Charts B p A₀ (initial B V W₀ p A₀ J K T pwr) γ (T+1) pwr := by
  refine ⟨hp,?_,Entry.jets q₀ hv hp hb,fun k _ => ⟨1,one_pos,?_⟩⟩
  · filter_upwards [hb] with i hi j
    obtain ⟨b⟩ := hi j
    exact rectangle q₀ hr b
  · simpa only [one_mul] using small q₀ hv hu hγ hp hb k

theorem frozen :
    ∀ᶠ P : ℝ in atTop,
      Corner.Complement.Charts B p A₀ (initial B V W₀ p A₀ J K T pwr) γ (T+1) P ∧
      Freeze v p B.d D U A₀ γ P (initial B V W₀ p A₀ J K T pwr) :=
  PulseFlow.frozen q₀.toPrepared hv hr (charts q₀ hv hu hγ hr hp hb) (smooth_frame q₀ hb)


end Corner.PulseJets
