module
public import Resonant.PulseMixed.Base

@[expose] public noncomputable section
namespace Corner.PulseMixed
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
open PulseCoeff Up
variable {O : Opens (ℝ × ℝ)} {E₀ : ℝ × ℝ → Field N} {Z₀ : ℝ × ℝ → X B}
  {l : ℕ} {j₀ : ControlLine} {σ : ι → ℝ} {π₀ : ι → ControlLine}
variable (q₀ : PulseCoeff.Selected B v D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀ J)
variable {R₁ : Refs N} {W₁ : Jets N} {χ₁ χ₂ : Line} {b₀ : ℝ} {S : Set (Data N)}
  {r₂ : Controls} {M : Coeff N} {h₀ : ℝ}

open Control
variable (c₀ : PulseMatch.Setting v B.d p R₁ W₁)

open PulseMatch
variable {G₀ G₁ : ℕ → ℝ → Controls → Field N} {m₀ : ℕ}


open LogBounds

lemma log_factor {g : Line} (hg : ContDiffAt ℝ ∞ g h) (l : ℕ) :
    logD l (fun t => (t*(1/2))*g t) h =
      ∑ j ∈ Finset.range (l+1), (l.choose j:ℝ) * (h*(1/2)) * logD (l-j) g h := by
  have ht : ContDiffAt ℝ ∞ (fun t : ℝ => t*(1/2)) h := by fun_prop
  change iteratedDeriv l ((fun t => h * Real.exp t * (1/2)) *
    (fun t => g (h * Real.exp t))) 0 = _
  rw [iteratedDeriv_mul (RefBuild.path_diff ht l) (RefBuild.path_diff hg l)]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact congrArg (fun c : ℝ => (l.choose j:ℝ)*c*logD (l-j) g h) (log_linear j h (1/2))

def weighted (p : Pulses N) (d : Data N) (R₁ : Refs N) (D : Set (E N)) (l j : ℕ) :
    ℕ → ℝ → Controls → Field N := fun _ h =>
  ((l.choose j:ℝ)*(h*(1/2))) • (fun r x => logD (l-j) (fun t => fullZ p d R₁ D t r x) h)

def series (p : Pulses N) (d : Data N) (R₁ : Refs N) (D : Set (E N)) (l : ℕ) :=
  ∑ j ∈ Finset.range (l+1), weighted p d R₁ D l j

lemma series_eq (hl : ContDiffAt ℝ ∞ (fun t => fullZ p d R₁ D t r₀ x) h) (l i : ℕ) :
    logD l (fun t => (t*(1/2))*fullZ p d R₁ D t r₀ x) h = series p d R₁ D l i h r₀ x := by
  rw [log_factor hl]
  simp only [series,Finset.sum_apply,weighted,Pi.smul_apply,smul_eq_mul]

lemma stationary (hd : Geometry d) (H : ℕ → ℝ) (k l : ℕ) :
    Envelope d H k (fun _ _ _ x => logD l (fun _ => d.p x) 1) := by
  apply Envelope.const hd
  exact fun x hx => log_smooth (F := fun _ => d.p) ((hd.mean_smooth _ hx).comp
    (1,x) contDiffAt_snd) l

include q₀ c₀ in
lemma products (k l : ℕ) :
    Envelope B.d p.H k (series p B.d R₁ D l) := by
  apply Envelope.sum B.ok q₀.built.1
  intro j
  apply (full q₀ c₀ (l-j) k).scale B.ok q₀.built.1
    (f := fun h => (l.choose j:ℝ)*(h*(1/2))) (show 0 < (l.choose j:ℝ)+1 by positivity)
  filter_upwards [Ioo_mem_nhdsGT one_pos] with h hh
  have hp : 0 < h := hh.1
  rw [abs_of_nonneg (by positivity : 0 ≤ (l.choose j:ℝ)*(h*(1/2)))]
  exact (mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith [hh.2])).trans (le_add_of_nonneg_right one_pos.le)


end Corner.PulseMixed
