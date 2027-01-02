module
public import Resonant.PulseTrack.Bounds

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


def param (B : Base N) (V : Family N) (W₀ : Past N) (p : Pulses N) (A₀ : Past N)
    (J : ℕ → ℕ) (i : ℕ) (j : ControlLine) (K : ℝ) (z : ℝ × ℝ) :=
  ScalarModel.scaled (p.H i ^ K) (mass B V W₀ p J i j z) (eigen B V W₀ p J i j z)
    (inverseOp B V W₀ p J i j z) (wave B V W₀ p J i j z) (physicalErr B p A₀ i j z)
    (pair B (wave B V W₀ p J i j z))

def width (B : Base N) (V : Family N) (W₀ : Past N) (p : Pulses N) (J : ℕ → ℕ)
    (i : ℕ) (j : ControlLine) (K : ℝ) (z : ℝ × ℝ) := mass B V W₀ p J i j z * (p.H i ^ K)^5

variable (hv : Calibrated v) (hI : Tendsto I R.l atTop) (hH : ∀ i, R.h i = p.H (I i))
  (π₀ : ι → ControlLine) (ht : Cost R true σ)
include q₀ hv hI hH ht

omit q₀ hv hI hH ht in
lemma reciprocal {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    {y : ι → M} {g : ι → M → ℝ} (h : Path R y false n g)
    (hne : ∀ᶠ i in R.l, g i (y i) ≠ 0)
    (hc : Cost R false (fun i => (g i (y i))⁻¹)) :
    Path R y false n (fun i t => (g i t)⁻¹) := by
  induction n with
  | zero => exact ⟨(h.reg.and hne).mono fun _ hi => hi.1.inv hi.2,hc⟩
  | succ n ih =>
    have hh := ih h.down
    apply hh.build
    intro v hv
    apply (((h.next hv).neg.mul hh).mul hh).congr
    filter_upwards [h.reg,hne] with i hr hz
    filter_upwards [nearby hr,hr.continuousAt.eventually_ne hz] with t hd ht
    have hin := (hd.inv ht).hasFDerivAt
    have he := hd.hasFDerivAt.mul hin
    have h1 : (fun x => g i x * (g i x)⁻¹) =ᶠ[𝓝 t] fun _ => 1 :=
      (hd.continuousAt.eventually_ne ht).mono fun _ h' => mul_inv_cancel₀ h'
    have heq := congrArg (fun L : M →L[ℝ] ℝ => L (v i))
      (he.unique ((hasFDerivAt_const (1:ℝ) t).congr_of_eventuallyEq h1))
    simp only [add_apply,smul_apply,zero_apply,smul_eq_mul] at heq
    simp only [Mixed.step]
    change fderiv ℝ (g i)⁻¹ t (v i) = _
    simp only [Pi.inv_apply] at heq
    field_simp at heq ⊢
    linarith

lemma inverse_mass_path (n : ℕ) :
    Path R (fun i => (σ i,(0:ℝ))) false n
      (fun i z => (mass B V W₀ p J (I i) (π₀ i) z)⁻¹) :=
  reciprocal (mass_path q₀ hv hI hH π₀ ht n)
    ((near_frame q₀ hv hI hH π₀ ht).mono fun _ h => h.self_of_nhds.oriented.2.ne')
    (inverse_mass q₀ hv hI hH π₀ ht)

omit q₀ hv hI ht hH in
lemma scale (hH : ∀ i, R.h i = p.H (I i)) (σ : ι → ℝ) (n : ℕ) (K : ℝ) :
    Path R (fun i => (σ i,(0:ℝ))) false n (fun i _ => p.H (I i)^K) ∧
      Path R (fun i => (σ i,(0:ℝ))) false n (fun i _ => (p.H (I i)^K)⁻¹) := by
  have hc := Cost.power R K
  have hh := inv_power R K
  simp only [hH] at hc hh
  exact ⟨Run.fixed hc,Run.fixed hh⟩

lemma width_path (n : ℕ) (K : ℝ) :
    Path R (fun i => (σ i,(0:ℝ))) false n (fun i => width B V W₀ p J (I i) (π₀ i) K) :=
  (mass_path q₀ hv hI hH π₀ ht n).mul ((scale hH σ n K).1.pow 5)

lemma inv_width (n : ℕ) (K : ℝ) :
    Path R (fun i => (σ i,(0:ℝ))) false n
      (fun i z => (width B V W₀ p J (I i) (π₀ i) K z)⁻¹) := by
  simp only [width,mul_inv_rev,← inv_pow]
  exact ((scale hH σ n K).2.pow 5).mul (inverse_mass_path q₀ hv hI hH π₀ ht n)

theorem param_path (n : ℕ) (K : ℝ) :
    Path R (fun i => (σ i,(0:ℝ))) false n (fun i => param B V W₀ p A₀ J (I i) (π₀ i) K) := by
  obtain ⟨hd,hi⟩ := scale hH σ n K
  have hu := (vec q₀ hv hI hH π₀ ht n 0).base
  have hg := hu.clm (W := X B →L[ℝ] ℝ) (pair B)
  have ho := op_path q₀ hv hI hH π₀ ht n
  have hm := mass_path q₀ hv hI hH π₀ ht n
  have hh := inverse_mass_path q₀ hv hI hH π₀ ht n
  have he := (error_fields q₀ hv hI hH (flat_zero ht) π₀ n 0).base
  have hc := (hd.prod (hd.mul hm)).prod
    (((ho.smul hd).prod (hu.smul hd)).prod (hg.smul (hd.mul hh)))
  have hf := ((ho.app he).smul (hi.pow 7).neg).prod
    ((hg.app he).mul ((hi.pow 10).mul hh))
  have hl := (eigen_path q₀ hv hI hH π₀ ht n).mul (inv_width q₀ hv hI hH π₀ ht n K)
  unfold param
  simp only [ScalarModel.scaled,ScalarModel.base,ScalarModel.forcing,div_eq_mul_inv,
    mul_inv_rev,← inv_pow]
  simp only [width,mul_inv_rev,← inv_pow] at hl
  exact (hc.prod hf).prod hl


end Corner.PulseTrack
