module
public import Resonant.PulseJets.First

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


/-- Each index carries its own choices of smooth witnesses, which
need not agree off the original closed domain. -/
structure Entry (B : Base N) (V : Family N) (W₀ : Past N) (p : Pulses N)
    (A₀ : Past N) (J : ℕ → ℕ) (γ K T pwr : ℝ) where
  index : ℕ
  line : ControlLine
  data : PulseReal.Bundle B V W₀ p A₀ J γ K T pwr index line

namespace Entry
local notation "Λ₀" => Entry B V W₀ p A₀ J γ K T pwr

def setAt (e : Λ₀) := {z : ℝ × ℝ × E N | InBox (p.H e.index) pwr T z.1 z.2.1 B z.2.2}

def indexRegime {M : Type} (hh : Down H) (u : M → ℕ) : Regime M :=
  ⟨comap u atTop,H ∘ u,(centers hh).down.comp tendsto_comap⟩

lemma eventually_index {M : Type} {hh : Down H} {u : M → ℕ} {f : M → Prop} :
    (∀ᶠ e in (indexRegime hh u).l, f e) ↔ ∀ᶠ i in atTop, ∀ e, u e = i → f e :=
  eventually_comap

lemma eventual {hh : Down p.H} {P : Λ₀ → Prop} :
    (∀ᶠ e in (indexRegime hh (fun e : Λ₀ => e.index)).l, P e) ↔
    ∀ᶠ i in atTop, ∀ j (b : PulseReal.Bundle B V W₀ p A₀ J γ K T pwr i j), P ⟨i,j,b⟩ := by
  rw [eventually_index]
  constructor
  · exact fun h => h.mono fun _ hi j b => hi ⟨_,j,b⟩ rfl
  intro h
  filter_upwards [h] with i hi e he
  subst i
  exact hi _ _

variable (q₁ : PulseCoeff.Selected B v D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀ J)
    (hv : Calibrated v) (hp : 0 < pwr)
include q₁ hv hp

theorem bounds (n : ℕ) :
    ∀ᶠ C : ℝ in atTop, ∀ᶠ i in atTop, ∀ j (b : PulseReal.Bundle B V W₀ p A₀ J γ K T pwr i j),
      Samples b n (C * p.H i ^ (-C)) := by
  let S := indexRegime q₁.built.1 (fun e : Λ₀ => e.index)
  let M := Λ₀ × ℝ × ℝ × E N
  let R := across S (fun e => e.setAt)
  let f := fun z : M => z.1.index
  have hi : Tendsto f R.l atTop := (show Tendsto (fun e : Λ₀ => e.index) S.l atTop from
    tendsto_comap).comp (range_fst S (fun e => e.setAt))
  have he : ∀ᶠ z in R.l, InBox (p.H (f z)) pwr T z.2.1 z.2.2.1 B z.2.2.2 :=
    over_iff.mpr (.of_forall fun _ _ h => h)
  have ht : Tendsto (fun z : M => z.2.1) R.l (𝓝 0) :=
    squeeze_zero_norm' (he.mono fun _ h => abs_le.mpr h.1) (R.rpow hp)
  have hb := (orders q₁ hv hi (fun _ => rfl) ht
    (π₀ := fun z : M => z.1.line) (fun z => z.1.data) he n).bound
  filter_upwards [hb] with C hc
  apply eventual (hh := q₁.built.1) (P := fun e : Λ₀ => Samples e.data n
    (C * p.H e.index ^ (-C))) |>.mp
  filter_upwards [over_iff.mp hc] with e he t x y h
  exact he (t,x,y) h

theorem jets (hB : Supported B V W₀ p A₀ J γ K T pwr) (k : ℕ) :
    ∃ C > (0:ℝ), ∀ᶠ i in atTop, ∀ j, RealJetBounds B.d.Ω (p.H i) (T+1) pwr
      (pulsePath p B.d A₀ (initial B V W₀ p A₀ J K T pwr) i j) k (C*(p.H i)^(-C)) := by
  obtain ⟨C,hC,h,h'⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((bounds (K := K) (T := T) q₁ hv hp k).and (bounds q₁ hv hp (k+1)))).exists
  refine ⟨C,hC,?_⟩
  filter_upwards [hB,h,h'] with i hi h₁ h₂ j
  obtain ⟨b⟩ := hi j
  exact first q₁ b (h₁ _ b) (h₂ _ b)

end Entry


end Corner.PulseJets
