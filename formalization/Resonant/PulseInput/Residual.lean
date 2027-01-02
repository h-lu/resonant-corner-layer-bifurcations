module
public import Resonant.PulseInput.Potential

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

def fieldAt (B : Base N) (p : Pulses N) (A₀ : Past N) (i : ℕ) (j : ControlLine) :=
  clocked (Corner.adjusted p B.d A₀ i) (p.H i) j

def resVec (B : Base N) (V : Family N) (W₀ : Past N) (p : Pulses N)
    (A₀ : Past N) (i : ℕ) (j : ControlLine) (z : ℝ × ℝ) :=
  let h := momentH (p.H i) z
  (h⁻¹ ^ 2) • ((-(h^3)) • ParamTrace.lap B (fieldAt B p A₀ i j) z +
    (baseVec B V W₀ p i j z - mean B)^2 - gap B ^ 2)

def resAt (B : Base N) (p : Pulses N) (A₀ : Past N) (i : ℕ) (j : ControlLine)
    (z : ℝ × ℝ) :=
  residual (p.dataAt B.d (alongControl j z.2)) (Corner.adjusted p B.d A₀ i
    (alongControl j z.2)) (timeH (p.H i) z.1)

def physicalErr (B : Base N) (p : Pulses N) (A₀ : Past N) (i : ℕ) (j : ControlLine)
    (z : ℝ × ℝ) := Directional.restrict B (resAt B p A₀ i j z)

include q₀
lemma res_lift (hs : Band B V (p.H i)) (j : ControlLine) :
    Lift B (region (p.H i)) (resAt B p A₀ i j) (resVec B V W₀ p A₀ i j) := by
  have hl := (adj_lift q₀ hs j).laplacian.smul
    (a := fun z => -(momentH (p.H i) z ^ 3)) (fun z _ => ((time_reg _).pow 3).neg.contDiffAt)
  have hu := ((base_lift q₀ hs j).sub (ParamTrace.constant B.ok.mean_smooth)).sq
  apply (((hl.add hu).sub (ParamTrace.constant B.ok.gap_smooth).sq).smul
    (a := fun z => (momentH (p.H i) z)⁻¹ ^ 2)
    (fun z hz => (((time_reg _).contDiffAt).inv (positive hs hz).ne').pow 2)).congr
  intro z hz
  have he := translated q₀.past (alongControl j z.2) (Ioo_subset_Icc_self hz)
  funext x
  have he' := congrFun he x
  simp only [Pi.sub_apply] at he'
  simp only [resAt,residual,Corner.F,he',Pi.sub_apply,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,momentH,clocked,div_eq_mul_inv,inv_pow]
  rw [mul_comm]
  rfl

lemma res_eq (hs : Band B V (p.H i)) (j : ControlLine) {z : ℝ × ℝ}
    (hz : z ∈ region (p.H i)) :
    physicalErr B p A₀ i j z = resVec B V W₀ p A₀ i j z := by
  have hl := res_lift q₀ hs j
  have he := restrict_real (B := B) (φ := resAt B p A₀ i j z)
    (fun x hx => (hl.slice hz x hx).continuousAt.continuousWithinAt)
  ext x
  exact (he x).symm.trans ((hl z hz).1 x)

lemma err_lift (hs : Band B V (p.H i)) (j : ControlLine) :
    Lift B (region (p.H i)) (resAt B p A₀ i j) (physicalErr B p A₀ i j) := by
  intro z hz
  rw [res_eq q₀ hs j hz]
  exact res_lift q₀ hs j z hz



variable (hv : Calibrated v) (hI : Tendsto I R.l atTop) (hH : ∀ i, R.h i = p.H (I i))
  (ht : Tendsto σ R.l (𝓝 0)) (π₀ : ι → ControlLine)
include hv hI hH ht

lemma lap_fields (n k : ℕ) :
    Fields R (fun i => (σ i,(0:ℝ))) false n k
      (fun i => ParamTrace.lap B (fieldAt B p A₀ (I i) (π₀ i))) := by
  apply ParamTrace.laplacian (A := fun i => region (p.H (I i))) _
    (adj_fields q₀ hv hI hH ht π₀ n (k+2))
  exact (eventual_band q₀.baseline.ref.1 hH ht).mono fun i hi =>
    ⟨hi.2,adj_lift q₀ hi.1 (π₀ i)⟩

theorem error_fields (n k : ℕ) :
    Fields R (fun i => (σ i,(0:ℝ))) false n k
      (fun i => physicalErr B p A₀ (I i) (π₀ i)) := by
  have hu := ((base_fields q₀ hv hI hH ht π₀ n k).sub
    (Run.smooth R _ B n k B.ok.mean_smooth)).sqField
  have hh := (Run.inv_clock ht n).fst (x := fun _ => (0:ℝ))
  have hc := (Run.clock ht n).fst (x := fun _ => (0:ℝ))
  simp only [hH] at hh hc
  have hl := (lap_fields q₀ hv hI hH ht π₀ n k).smul (hc.pow 3).neg
  have hs := ((hl.add hu).sub (Run.smooth R _ B n k B.ok.gap_smooth).sqField).smul (hh.pow 2)
  apply hs.congr
  filter_upwards [eventual_band q₀.baseline.ref.1 hH ht] with i hi
  filter_upwards [(region _).isOpen.eventually_mem hi.2] with z hz
  exact res_eq q₀ hi.1 (π₀ i) hz


end Corner.PulseInput
