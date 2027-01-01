module
public import Resonant.PulseInput.Total
public import Resonant.ParamTrace.Algebra
public import Resonant.Mixed.Sampling
public import Resonant.PulseLine.Physical

@[expose] public noncomputable section
namespace Corner.PulseInput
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


def Band (B : Base N) (V : Family N) (r : ℝ) :=
  ∀ h ∈ Icc (r/2) (2*r), At B V h

lemma band (hu : SmoothN B.d V) (R : Regime ι) : ∀ᶠ i in R.l, Band B V (R.h i) := by
  obtain ⟨ε,he,hg⟩ := interval B hu
  exact R.down.eventually (on_window ((eventually_mem_set.mpr (Ioo_mem_nhdsGT he)).mono fun h hh => hg h hh))

def baseVec (B : Base N) (V : Family N) (W₀ : Past N) (p : Pulses N)
    (i : ℕ) (j : ControlLine) (z : ℝ × ℝ) : X B :=
  LogBounds.ref B V (timeH (p.H i) z.1) + heldVec B (W₀ i) (p.H i) j z

def adjVec (B : Base N) (V : Family N) (W₀ : Past N) (p : Pulses N)
    (i : ℕ) (j : ControlLine) (z : ℝ × ℝ) : X B :=
  baseVec B V W₀ p i j z + sumVec B p j z

lemma ref_lift (hs : Band B V r) :
    Lift B (region r) (fun z => V (timeH r z.1))
      (fun z => LogBounds.ref B V (timeH r z.1)) := by
  intro z hz
  have h := hs _ (Ioo_subset_Icc_self hz)
  refine ⟨trace_eq B (fun x hx => (h.smooth x hx).comp (f := fun y => (_,y)) x
    (contDiffAt_const.prodMk contDiffAt_id)),fun x hx => ?_⟩
  exact (h.smooth x hx).comp (z,x) ((((time_smooth r).comp
    (contDiff_fst.comp contDiff_fst)).prodMk contDiff_snd).contDiffAt)

include q₀
lemma base_lift (hs : Band B V (p.H i)) (j : ControlLine) :
    Lift B (region (p.H i)) (clocked (base V W₀ i) (p.H i) j) (baseVec B V W₀ p i j) :=
  (ref_lift hs).add (lift_vec (q₀.window i) j)

lemma adj_lift (hs : Band B V (p.H i)) (j : ControlLine) :
    Lift B (region (p.H i)) (clocked (Corner.adjusted p B.d A₀ i) (p.H i) j)
      (adjVec B V W₀ p i j) := by
  apply ((base_lift q₀ hs j).add (sum_lift q₀.terms j)).congr
  intro z hz
  unfold clocked
  rw [(q₀.past.identity i (Ioo_subset_Icc_self hz) _).eq_of_nhds]
  simp only [base, Pi.add_apply, RefBuild.fixed]
  abel

variable (hv : Calibrated v) (hI : Tendsto I R.l atTop) (hH : ∀ i, R.h i = p.H (I i))
  (ht : Tendsto σ R.l (𝓝 0)) (π₀ : ι → ControlLine)
include hv hI hH ht

lemma base_fields (n k : ℕ) :
    Fields R (fun i => (σ i,(0:ℝ))) false n k (fun i => baseVec B V W₀ p (I i) (π₀ i)) := by
  have h : ∀ᶠ i in R.l, Window B.d (W₀ (I i)) (I i) (R.h i) :=
    .of_forall fun i => (hH i).symm ▸ q₀.window (I i)
  have hg := ((Mixed.reference hv q₀.label q₀.baseline.ref ht n k).fst
    (x := fun _ => (0:ℝ))).add (PulseCoeff.field h hI ht π₀ n k)
  unfold timeRef at hg
  simp only [hH] at hg
  exact hg

lemma adj_fields (n k : ℕ) :
    Fields R (fun i => (σ i,(0:ℝ))) false n k (fun i => adjVec B V W₀ p (I i) (π₀ i)) :=
  (base_fields q₀ hv hI hH ht π₀ n k).add (sum_fields q₀.terms ht π₀ n k)


end Corner.PulseInput
