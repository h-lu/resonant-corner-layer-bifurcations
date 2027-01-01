module
public import Resonant.PulseMatch.Exterior

@[expose] public noncomputable section
namespace Corner.PulseMatch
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
variable (c₀ : Setting v B.d p R₁ W₁)


lemma scale {f : Controls → ℝ} (hf : Bound f a) (c : ℝ) :
    Bound (fun r => c * f r) (|c| * a) := by
  intro r hr
  have h {x : ℝ} (hx : ‖x‖ ≤ a) : ‖c*x‖ ≤ |c| * a := by
    rw [norm_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
  refine ⟨h (hf r hr).1,fun u hu => ?_⟩
  obtain ⟨v,hv,hb⟩ := (hf r hr).2 u hu
  exact ⟨_,hv.const_mul c,h hb⟩

lemma gap_formula (hh : 0 < h) (i : ℕ) (r : Controls) :
    gap p d A₀ R₁ D i h r x =
      h/2 * (currentZ p d A₀ i h r x - fullZ p d R₁ D h r x) := by
  rw [gap,Pi.sub_apply,currentZ,fullZ,Z,Z]
  field_simp
  ring

include q₀ c₀

theorem inside (hv : Calibrated v) (hr : ρ < B.d.r₀) (n : ℕ) :
    ∀ᶠ i in atTop, ∀ h ∈ grid p.H i, ∀ x ∈ coreTube B.d D h,
      Bound (fun r => gap p B.d A₀ R₁ D i h r x) (h^n) := by
  have hh := q₀.built.1
  have hc := central c₀ hv B.ok q₀.label hr q₀.built.2.1 q₀.terms q₀.baseline.ref n
  filter_upwards [grid_soon hh hc,grid_soon hh (Ioo_mem_nhdsGT one_pos)]
    with i hi hs h hb x hx
  have hp := grid_pos hh hb
  refine ((scale (hi _ hb _ hx) (h/2)).mono ?_).congr ?_
  · rw [abs_of_pos (half_pos hp),← two_mul,← mul_assoc,div_mul_cancel₀ _ two_ne_zero]
    exact mul_le_of_le_one_left (pow_nonneg hp.le _) (hs _ hb).2.le
  intro r u _ _
  refine .of_forall fun t => ?_
  rw [gap_formula hp,current q₀ hb]
  simp only [Z,fullZ,base,Pi.add_apply,off q₀.past q₀.label hb hx,add_zero]


end Corner.PulseMatch
