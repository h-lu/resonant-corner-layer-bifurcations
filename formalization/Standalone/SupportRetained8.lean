module
public import Mathlib

/-! Self-contained statement of the supporting results below. The definitions
follow the corresponding Corner modules. Only the listed goals are open. -/
@[expose] public noncomputable section
namespace Corner
open Set Filter MeasureTheory Topology
open scoped ContDiff Classical InnerProductSpace
set_option autoImplicit false
variable {N : ℕ}

section -- Corner.Basic

def Down (H : ℕ → ℝ) := (∀ i, 0 < H i) ∧ Antitone H ∧ Tendsto H atTop (𝓝 0)
end

section -- Corner.Normal

abbrev Line := ℝ → ℝ
end

section -- Corner.Variation

abbrev VarLevel := ℝ → ℝ → ℂ → ℂ

abbrev VarMinimum := ℝ → Line

def VariationBound (f : ℝ → ℂ) (a c : ℝ) :=
  DifferentiableAt ℝ f a ∧ ‖f a‖ ≤ c ∧ ‖deriv f a‖ ≤ c

def DiskAt (μ : ℝ → ℂ → ℂ) (m : Line) (t r : ℝ) :=
  ContDiffAt ℝ ∞ m t ∧ μ t 0 = 0 ∧
  ∀ Y : ℂ, ‖Y‖ < r →
    AnalyticAt ℂ (μ t) Y ∧ ContDiffAt ℝ ∞ (fun u => μ u Y) t ∧
    μ t (star Y) = star (μ t Y)

def AnalyticBounds {ι : Type} (H : ℕ → ℝ) (p b : ℝ)
    (μ : ℕ → ι → VarLevel) (m : ℕ → ι → VarMinimum) :=
  (∀ᶠ i in atTop, ∀ j a, |a| < 1 → ∀ t : ℝ, |t| ≤ (H i)^p →
    DiskAt (μ i j a) (m i j a) t ((H i)^b)) ∧
  (∀ k : ℕ, ∃ C > (0 : ℝ), ∀ᶠ i in atTop, ∀ j a, |a| < 1 → ∀ t : ℝ, |t| ≤ (H i)^p →
    VariationBound (fun d => Complex.ofReal (iteratedDeriv k (m i j d) t)) a (C*(H i)^(-C)) ∧
    ∀ Y : ℂ, ‖Y‖ < (H i)^b →
      VariationBound (fun d => iteratedDeriv k (fun u => μ i j d u Y) t) a (C*(H i)^(-C))) ∧
  (∀ K > (0 : ℝ), ∃ C > 0, ∀ᶠ i in atTop, ∀ j a, |a| < 1 →
    |m i j a 0| + |deriv (m i j a) 0| ≤ C*(H i)^K) ∧
  ∀ ε > (0 : ℝ), ∀ᶠ i in atTop, ∀ j a, |a| < 1 →
    ‖deriv (μ i j a 0) 0 - 2‖ ≤ ε

def SplitScale (μ : ℝ → ℂ → ℂ) (m s : Line) (t r : ℝ) :=
  ContDiffAt ℝ ∞ s t ∧ 0 < s t ∧ |m t| < r^2/2 ∧
  ∃ D E₀ : ℂ → ℂ, (∀ v : ℂ, ‖v‖ < r^2 → AnalyticAt ℂ D v ∧ AnalyticAt ℂ E₀ v ∧
      D (star v) = star (D v) ∧ E₀ (star v) = star (E₀ v)) ∧
    (∀ Y : ℂ, ‖Y‖ < r → μ t Y = 2*Y*D (Y^2) + Y^2*E₀ (Y^2)) ∧
    0 < (D (-(m t : ℂ))).re ∧ (s t : ℂ) * (D (-(m t : ℂ)))^2 = 1 ∧
    (m t < 0 →
      let y : ℂ := Real.sqrt (-m t)
      (μ t y - μ t (-y))^2 = ((-16*m t/s t : ℝ) : ℂ))

def ScaleVariations {ι : Type} (H : ℕ → ℝ) (p b : ℝ)
    (μ : ℕ → ι → VarLevel) (m : ℕ → ι → VarMinimum) :=
  ∀ᶠ P₀ in atTop, p < P₀ ∧ ∃ s : ℕ → ι → VarMinimum,
    (∀ ε > (0 : ℝ), ∀ᶠ i in atTop, ∀ j a, |a| < 1 → ∀ t : ℝ, |t| ≤ (H i)^P₀ →
      SplitScale (μ i j a) (m i j a) (s i j a) t ((H i)^b) ∧ |s i j a t - 1| ≤ ε) ∧
    ∀ k : ℕ, ∃ C > (0 : ℝ), ∀ᶠ i in atTop, ∀ j a, |a| < 1 → ∀ t : ℝ, |t| ≤ (H i)^P₀ →
      VariationBound (fun d => Complex.ofReal (iteratedDeriv k (s i j d) t)) a (C*(H i)^(-C))
end

/-- Lemma 6.2, the even and odd holomorphic decomposition (6.10a,b).
This auxiliary statement isolates the uniform derivative estimate conditional
on the polynomial disk bounds, with an arbitrary family of data directions. -/
theorem separationVariation {ι : Type} (H : ℕ → ℝ) (hh : Down H)
    (p b : ℝ) (hp : 0 < p) (hb : 0 < b)
    (μ : ℕ → ι → VarLevel) (m : ℕ → ι → VarMinimum)
    (h : AnalyticBounds H p b μ m) : ScaleVariations H p b μ m := by
  sorry

end Corner
