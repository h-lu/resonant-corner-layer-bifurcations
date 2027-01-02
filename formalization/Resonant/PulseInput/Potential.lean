module
public import Resonant.PulseInput.Reference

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

def momentH (r : ℝ) (z : ℝ × ℝ) := timeH r z.1

lemma positive (hs : Band B V r) {z : ℝ × ℝ} (hz : z ∈ region r) : 0 < momentH r z :=
  (hs _ (Ioo_subset_Icc_self hz)).pos

lemma time_reg (r : ℝ) : ContDiff ℝ ∞ (momentH r) :=
  (time_smooth r).comp contDiff_fst

def potVec (B : Base N) (V : Family N) (W₀ : Past N) (p : Pulses N)
    (i : ℕ) (j : ControlLine) (z : ℝ × ℝ) :=
  (2 * (momentH (p.H i) z)⁻¹ ^ 3 : ℝ) • (baseVec B V W₀ p i j z - mean B)

def physicalPot (B : Base N) (V : Family N) (W₀ : Past N) (p : Pulses N)
    (i : ℕ) (j : ControlLine) (z : ℝ × ℝ) :=
  potential B (base V W₀ i (alongControl j z.2)) (timeH (p.H i) z.1)

include q₀
lemma pot_lift (hs : Band B V (p.H i)) (j : ControlLine) :
    Lift B (region (p.H i)) (fun z => scalarPot B.d (base V W₀ i (alongControl j z.2))
      (timeH (p.H i) z.1)) (potVec B V W₀ p i j) := by
  apply (((base_lift q₀ hs j).sub (ParamTrace.constant B.ok.mean_smooth)).smul
    (a := fun z => 2 * (momentH (p.H i) z)⁻¹ ^ 3)
    (fun z hz => contDiffAt_const.mul
      ((((time_reg _).contDiffAt).inv (positive hs hz).ne').pow 3))).congr
  intro z _
  funext x
  simp only [scalarPot,Z,clocked,momentH,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,
    div_eq_mul_inv,← inv_pow]
  ring

lemma pot_eq (hs : Band B V (p.H i)) (j : ControlLine) {z : ℝ × ℝ}
    (hz : z ∈ region (p.H i)) :
    physicalPot B V W₀ p i j z = potVec B V W₀ p i j z := by
  have hb := Ioo_subset_Icc_self hz
  have ht := at_base q₀.past q₀.terms hb (hs _ hb) (alongControl j z.2)
  ext x
  exact (ht.eval x).symm.trans ((pot_lift q₀ hs j z hz).1 x)

variable (hv : Calibrated v) (hI : Tendsto I R.l atTop) (hH : ∀ i, R.h i = p.H (I i))
  (ht : Tendsto σ R.l (𝓝 0)) (π₀ : ι → ControlLine)

omit q₀ in
lemma eventual_band (q : SmoothN B.d V) (hH : ∀ i, R.h i = p.H (I i))
    (ht : Tendsto σ R.l (𝓝 0)) :
    ∀ᶠ i in R.l, Band B V (p.H (I i)) ∧ (σ i,(0:ℝ)) ∈ region (p.H (I i)) := by
  exact ((band q R).and (in_region ht)).mono fun i hi => hH i ▸ hi

include hv hI hH ht
theorem potential_fields (n k : ℕ) :
    Fields R (fun i => (σ i,(0:ℝ))) false n k
      (fun i => physicalPot B V W₀ p (I i) (π₀ i)) := by
  have hu := (base_fields q₀ hv hI hH ht π₀ n k).sub
    (Run.smooth R _ B n k B.ok.mean_smooth)
  have hh := (Run.inv_clock ht n).fst (x := fun _ => (0:ℝ))
  simp only [hH] at hh
  have hs := hu.smul ((Run.const R _ n (2:ℝ)).mul (hh.pow 3))
  apply hs.congr
  filter_upwards [eventual_band q₀.baseline.ref.1 hH ht] with i hi
  filter_upwards [(region _).isOpen.eventually_mem hi.2] with z hz
  exact pot_eq q₀ hi.1 (π₀ i) hz


end Corner.PulseInput
