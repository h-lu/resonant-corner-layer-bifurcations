module
public import Resonant.PulseBox.Tail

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


lemma pull {Y Z : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {I : Opens Y} {J : Opens Z}
    {f : Y → X B} {g : Z → Y} (hf : Panel I B n f) (hg : ContDiffOn ℝ ∞ g (J : Set Z))
    (hm : MapsTo g (J : Set Z) I) : Panel J B n (fun t => f (g t)) := by
  induction n generalizing f with
  | zero => exact ContDiffOn.comp hf hg hm
  | succ n ih =>
    obtain ⟨hs,p,he,hp⟩ := hf
    exact ⟨hs.comp hg hm,fun j t => p j (g t),fun t ht => he _ (hm ht),fun j => ih (hp j)⟩

lemma covers {I J : Opens (ℝ × ℝ)} (he : Lift B I E₀ Z₀) (hs : ∀ t ∈ J, t ∈ I) :
    Lift B J E₀ Z₀ := fun t ht => he t (hs t ht)

variable (hb : PulseInput.Band B V (p.H i))
include q₀ hb

lemma eigen_reg (hz : ξ ∈ chartOpen B V W₀ p A₀ J γ K T i j₀) :
    ContDiffAt ℝ ∞ (eigen B V W₀ p J i j₀) ξ := by
  have hs := PulseTrack.smooth q₀ hb j₀ (PulseWindow.valid hz).1 (frame_near hz)
  apply ((((time_reg (p.H i)).contDiffAt (x := ξ)).pow 2).mul hs.1).congr_of_eventuallyEq
  exact .of_forall fun z => level_eq B _ _ _

lemma vec_reg (hz : ξ ∈ chartOpen B V W₀ p A₀ J γ K T i j₀) :
    ContDiffAt ℝ ∞ (PulseTrack.wave B V W₀ p J i j₀) ξ :=
  (PulseTrack.smooth q₀ hb j₀ (PulseWindow.valid hz).1 (frame_near hz)).2

lemma err_reg (hz : ξ ∈ chartOpen B V W₀ p A₀ J γ K T i j₀) :
    ContDiffAt ℝ ∞ (physicalErr B p A₀ i j₀) ξ :=
  (err_lift q₀ hb j₀).smooth.contDiffAt ((region _).isOpen.mem_nhds (PulseWindow.valid hz).1)

lemma op_reg (hz : ξ ∈ chartOpen B V W₀ p A₀ J γ K T i j₀) :
    ContDiffAt ℝ ∞ (inverseOp B V W₀ p J i j₀) ξ := by
  have hf := (PulseWindow.valid hz).2.1
  exact right_smooth (s := momentH (p.H i)) (f := physicalPot B V W₀ p i j₀)
    (l := eigen B V W₀ p J i j₀) (g := PulseTrack.wave B V W₀ p J i j₀)
    (at_frame hf.margin hf.unit) (time_reg _).contDiffAt
    (pot_reg q₀ hb j₀ (PulseWindow.valid hz).1) (eigen_reg q₀ hb hz) (vec_reg q₀ hb hz)

lemma graph_reg (hw : w₀ ∈ graphOpen B V W₀ p A₀ J γ K T i j₀) :
    ContDiffAt ℝ ∞ (PulseBox.whole B V W₀ p A₀ J K i j₀) w₀ ∧
    ContDiffAt ℝ ∞ (PulseBox.answer B V W₀ p A₀ J K i j₀) w₀ := by
  have hv := (vec_reg q₀ hb hw.1).comp (f := Prod.fst) w₀ contDiffAt_fst
  have he := (err_reg q₀ hb hw.1).comp (f := Prod.fst) w₀ contDiffAt_fst
  have hh : ContDiffAt ℝ ∞ (PulseBox.whole B V W₀ p A₀ J K i j₀) w₀ :=
    wave_smooth (A := inverseOp B V W₀ p J i j₀ ∘ Prod.fst)
      (v' := PulseTrack.wave B V W₀ p J i j₀ ∘ Prod.fst)
      (e := physicalErr B p A₀ i j₀ ∘ Prod.fst) (f := Prod.snd) (PulseBox.good hw)
      ((op_reg q₀ hb hw.1).comp w₀ contDiffAt_fst) hv he contDiffAt_snd
  exact ⟨hh,scalar_smooth ((eigen_reg q₀ hb hw.1).comp w₀ contDiffAt_fst) hv he hh contDiffAt_snd⟩


end Corner.PulsePanel
