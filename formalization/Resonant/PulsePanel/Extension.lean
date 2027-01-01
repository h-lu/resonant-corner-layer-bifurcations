module
public import Resonant.PulsePanel.Draw
public import Resonant.FirstTrace.Frame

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


open FirstTrace

namespace Patch
variable (P : Patch B V W₀ p A₀ J γ K T pwr i j₀)

def mode (a : ℝ) (z : ℝ × E N) := P.φ (z.1,a) z.2
def correction (a : ℝ) (z : (ℝ × ℝ) × E N) :=
  P.ψ ((z.1.1,a),z.1.2) z.2 - z.1.2 * P.φ (z.1.1,a) z.2

lemma mode_ext :
    Extension (timeBox (p.H i) pwr ×ˢ B.d.closed)
      (fun a => Function.uncurry (real B V W₀ p A₀ J K T pwr i (alongControl j₀ a)).ψ)
      P.mode := by
  filter_upwards [P.around] with a ha
  refine ⟨fun z hz => (ha.vec hz.1).1 hz.2,fun z hz =>
    ⟨(ha.vec hz.1).2 z.2 hz.2,?_⟩⟩
  exact ((P.vec _ (ha.1 _ hz.1)).2 _ hz.2).comp
    (f := fun y : ℝ × ℝ × E N => ((y.2.1,y.1),y.2.2)) (a,z)
    ((contDiffAt_snd.fst.prodMk contDiffAt_fst).prodMk contDiffAt_snd.snd)

lemma correction_ext :
    Extension ((timeBox (p.H i) pwr ×ˢ timeBox (p.H i) (T+1)) ×ˢ B.d.closed)
      (fun a z => (real B V W₀ p A₀ J K T pwr i (alongControl j₀ a)).z z.1.1 z.1.2 z.2)
      P.correction := by
  filter_upwards [P.around] with a ha
  constructor
  · intro z hz
    have hw := (ha.whole hz.1.1 hz.1.2).1 hz.2
    have hv := (ha.vec hz.1.1).1 hz.2
    simp only [RealChart.w,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hv] at hw
    exact eq_sub_of_add_eq' hw
  intro z hz
  constructor
  · have hw := ((ha.selected _ hz.1.1).2.2 _ hz.1.2).self_of_nhds.2 z.2 hz.2
    have hv := ((ha.vec hz.1.1).2 z.2 hz.2).comp
      (f := fun y : (ℝ × ℝ) × E N => (y.1.1,y.2)) z
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)
    exact hw.sub (contDiffAt_fst.snd.mul hv)
  have hw := ((P.whole _ (ha.2 _ hz.1.1 _ hz.1.2)).2 _ hz.2).comp
    (f := fun y : ℝ × (ℝ × ℝ) × E N => (((y.2.1.1,y.1),y.2.1.2),y.2.2)) (a,z)
    (((contDiffAt_snd.fst.fst.prodMk contDiffAt_fst).prodMk contDiffAt_snd.fst.snd).prodMk
      contDiffAt_snd.snd)
  have hv := ((P.vec _ (ha.1 _ hz.1.1)).2 _ hz.2).comp
    (f := fun y : ℝ × (ℝ × ℝ) × E N => ((y.2.1.1,y.1),y.2.2)) (a,z)
    ((contDiffAt_snd.fst.fst.prodMk contDiffAt_fst).prodMk contDiffAt_snd.snd)
  exact hw.sub (contDiffAt_snd.fst.snd.mul hv)

end Patch


end Corner.PulsePanel
