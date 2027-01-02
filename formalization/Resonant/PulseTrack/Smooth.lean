module
public import Resonant.PulseTrack.Margin

@[expose] public noncomputable section
namespace Corner.PulseTrack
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


variable {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
  {s : M} {C₀ : M → Family N} {h₀ : M → ℝ}

theorem smooth_pair (hm : ∀ᶠ x in 𝓝 s, Margin B (C₀ x) (h₀ x) i a)
    (hh : ContDiffAt ℝ ∞ h₀ s)
    (hp : ContDiffAt ℝ ∞ (fun x => potential B (C₀ x) (h₀ x)) s)
    (hs : Isolate.Frame B (C₀ s) (h₀ s) i a b) :
    ContDiffAt ℝ ∞ (fun x => level B (C₀ x) i (h₀ x)) s ∧
    ContDiffAt ℝ ∞ (fun x => vector B (C₀ x) i (h₀ x)) s ∧
    ∀ᶠ x in 𝓝 s, Isolate.Frame B (C₀ x) (h₀ x) i a b := by
  let P := fun x => potential B (C₀ x) (h₀ x)
  obtain ⟨l,e,hl,he,hg⟩ := (hs.margin.simple hs.unit.fixed hs.unit.norm).local_pair
  have hu := hg.self_of_nhds
  have hx : ContDiffAt ℝ ∞ (fun x => h₀ x ^ 2 * l (P x)) s :=
    (hh.pow 2).mul (hu.1.comp s hp)
  have hy : ContDiffAt ℝ ∞ (fun x => e (P x)) s := hu.2.1.comp s hp
  have hc : |h₀ s ^ 2 * l (P s)| < 3*a/4 := by
    rw [show l (P s) = _ from hl,← level_eq]
    linarith [hs.margin.pos,hs.margin.center]
  have hb := hx.continuousAt.abs.eventually (gt_mem_nhds hc)
  have hd : b/2 < Isolate.moment (e (P s)) := by
    rw [show e (P s) = _ from he]
    exact hs.lower
  have hm' := ((moment_smooth B).continuous.continuousAt.comp hy.continuousAt).eventually
    (lt_mem_nhds hd)
  have ha : ∀ᶠ x in 𝓝 s, level B (C₀ x) i (h₀ x) = h₀ x ^ 2 * l (P x) ∧
      vector B (C₀ x) i (h₀ x) = e (P x) ∧ Isolate.Frame B (C₀ x) (h₀ x) i a b := by
    filter_upwards [hm,hb,hm',hp.continuousAt.eventually hg] with x hm hb hm' hg
    have hn := near_level hm hg.2.2.2 hg.2.2.1 hb
    have hv : UnitAt B (C₀ x) (h₀ x) i (e (P x)) := by
      refine ⟨?_,hg.2.2.1⟩
      rw [reduced,hn,mul_div_cancel_left₀ _ (pow_ne_zero 2 hm.reg.pos.ne')]
      exact hg.2.2.2
    have ht := vector_eq hm (v := e (P x)) ⟨hv,(half_pos hs.pos).trans hm'⟩
    exact ⟨hn,ht,hm,ht.symm ▸ hv,by rw [ht]; exact hm',hs.pos⟩
  exact ⟨hx.congr_of_eventuallyEq (ha.mono fun _ h => h.1),
    hy.congr_of_eventuallyEq (ha.mono fun _ h => h.2.1),ha.mono fun _ h => h.2.2⟩

def coeff (V : Family N) (W₀ : Past N) (i : ℕ) (j : ControlLine) (z : ℝ × ℝ) :=
  base V W₀ i (alongControl j z.2)
def eigen (B : Base N) (V : Family N) (W₀ : Past N) (p : Pulses N)
    (J : ℕ → ℕ) (i : ℕ) (j : ControlLine) (z : ℝ × ℝ) :=
  level B (coeff V W₀ i j z) (J i) (momentH (p.H i) z)
def wave (B : Base N) (V : Family N) (W₀ : Past N) (p : Pulses N)
    (J : ℕ → ℕ) (i : ℕ) (j : ControlLine) (z : ℝ × ℝ) :=
  vector B (coeff V W₀ i j z) (J i) (momentH (p.H i) z)

def framed (B : Base N) (V : Family N) (W₀ : Past N) (p : Pulses N)
    (J : ℕ → ℕ) (γ : ℝ) (i : ℕ) (j : ControlLine) (z : ℝ × ℝ) :=
  Isolate.Frame B (coeff V W₀ i j z) (momentH (p.H i) z) (J i) (p.H i ^ p.L) (p.H i ^ γ)


end Corner.PulseTrack
