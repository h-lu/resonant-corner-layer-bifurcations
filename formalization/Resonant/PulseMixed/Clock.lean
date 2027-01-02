module
public import Resonant.PulseMixed.Increment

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


def span := Icc (-Real.log 2) (Real.log 2)

lemma length : 0 < Real.log 2 := Real.log_pos (by norm_num)

lemma forward (hh : Down H) (i : ℕ) (ht : t ∈ span) : timeH (H i) t ∈ grid H i := by
  have h₁ := Real.exp_le_exp.mpr ht.1
  have h₂ := Real.exp_le_exp.mpr ht.2
  rw [Real.exp_neg,Real.exp_log two_pos] at h₁
  rw [Real.exp_log two_pos] at h₂
  rw [grid,timeH,div_eq_mul_inv,mul_comm 2]
  exact ⟨mul_le_mul_of_nonneg_left h₁ (hh.1 i).le,mul_le_mul_of_nonneg_left h₂ (hh.1 i).le⟩

lemma backward (hh : Down H) (ht : h ∈ grid H i) : ∃ t ∈ span, h = timeH (H i) t := by
  have hp := hh.1 i
  have hr := grid_pos hh ht
  refine ⟨Real.log (h / H i),?_,?_⟩
  · have h₁ : (2:ℝ)⁻¹ ≤ h / H i := by rw [le_div_iff₀ hp]; linarith [ht.1]
    have h₂ := (div_le_iff₀ hp).mpr ht.2
    exact ⟨by rw [← Real.log_inv]; exact Real.log_le_log (by positivity) h₁,
      Real.log_le_log (by positivity) h₂⟩
  · rw [timeH,Real.exp_log (by positivity),mul_div_cancel₀ _ hp.ne']

open FirstTrace
lemma commute {M : ℝ → Line} (hs : ContDiffAt ℝ ∞ (Function.uncurry M) (0,t)) (l : ℕ) :
    HasDerivAt (fun a => iteratedDeriv l (M a) t) (iteratedDeriv l (speed M) t) 0 := by
  have hi := (smooth l hs).comp (f := fun a => (a,t)) 0
    (contDiffAt_id.prodMk contDiffAt_const)
  have hj := (hi.differentiableAt (by simp)).hasDerivAt
  have hk := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin l => ℝ) ℝ
    (fun _ => 1)).hasFDerivAt.comp_hasDerivAt 0 hj
  simp only [iteratedDeriv_eq_iteratedFDeriv]
  rw [← exchange hs]
  exact hk

/-- Both the value and the first control variation are tested against the same time scale. -/
def Tracks (d : Data N) (H : ℕ → ℝ) (L : ℕ → ℕ → ℝ → Controls → Field N) :=
  ∀ᶠ i in atTop, ∀ x ∈ d.closed, ∀ r u, Box r → Box u → ∃ f g : Line,
    ∀ t ∈ span, ContDiffAt ℝ ∞ f t ∧ ContDiffAt ℝ ∞ g t ∧
      ∀ l, L l i (timeH (H i) t) r x = iteratedDeriv l f t ∧
        HasDerivAt (fun a => L l i (timeH (H i) t) (move r u a) x) (iteratedDeriv l g t) 0


end Corner.PulseMixed
