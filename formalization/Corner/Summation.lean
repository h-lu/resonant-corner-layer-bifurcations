module
public import Corner.Cylinder

/-! Jet summation on one compact interval of shapes. Parameter derivatives
act on the model in fixed angular coordinates. The realized references in
Summed are tested separately for each domain and shape. -/
@[expose] public noncomputable section
namespace Corner
open Set Filter MeasureTheory Topology
open scoped ContDiff Classical
set_option autoImplicit false

/-- A genuine compact interval in the open parameter interval. -/
def ShapeInterval (I K : Set ℝ) :=
  K ⊆ I ∧ ∃ a b : ℝ, a < b ∧ K = Icc a b

/-- Unscaled normal variable s, before s = a(x) z. -/
abbrev ShapeJets := ℕ → ℝ → ℝ → Line

def radialVolume (M : Cylinder) (x r : ℝ) := M.c r x * M.b r x
def meanCurvature (M : Cylinder) (x r : ℝ) :=
  deriv (radialVolume M x) r / radialVolume M x r

/-- Laplacian of an azimuth-independent function at fixed physical r.
The tangential length factors in x and φ are ac/ρ and b. -/
def parallelLap (M : Cylinder) (r : ℝ) (u : Line) (x : ℝ) :=
  let lengthX := fun y => M.a y * M.c r y / M.ρ
  deriv (fun y => M.b r y * deriv u y / lengthX y) x / (lengthX x * M.b r x)

/-- Coefficient of h^j in (3.4), after canceling the h in q(hs).
The supplied q and Δp jets are derivatives and therefore use factorials. -/
def formalDefect (f : Revolution) (ρ : ℝ) (M : Cylinder) (y : Line)
    (W : ShapeJets) (j : ℕ) (x s h : ℝ) :=
  let w := fun t u => ∑ l ∈ Finset.range (j+1), h^l * W l ρ t u
  let q := ∑ l ∈ Finset.range (j+1),
    h^l * s^(l+1) * f.qjet (l+1) ρ (y x) / (l+1).factorial
  let p := ∑ l ∈ Finset.range (j+1),
    (h*s)^l * f.pjet l ρ (y x) / l.factorial
  let r := h*s
  (-iteratedDeriv 2 (fun t => w t x) s) + (w s x)^2 - q^2 - h*p -
    h * meanCurvature M x r * deriv (fun t => w t x) s - h^2 * parallelLap M r (w s) x

def JetRecursion (v : Normal) (f : Revolution) (ρ : ℝ) (M : Cylinder)
    (y : Line) (W : ShapeJets) :=
  (∀ x, 0 < deriv y x ∧ y (x+period) = y x + period) ∧
  M.γ = f.γ ρ ∘ y ∧ M.n = f.normal ρ ∘ y ∧
  (∀ x s, W 0 ρ s x = v.lower (s / M.a x) / (M.a x)^2) ∧
  (∀ x z, M.first z x = W 1 ρ (M.a x*z) x) ∧
  ∀ j x s, iteratedDeriv j (formalDefect f ρ M y W j x s) 0 = 0

def scaledTerm (M : ℝ → Cylinder) (W : ShapeJets) (θ : Line) (ε : ℕ → ℝ)
    (j : ℕ) (ρ h z x : ℝ) :=
  θ (h / ε j) * h^(j+1) * W (j+1) ρ ((M ρ).a x*z) x

/-- Logarithmic derivatives at fixed z,x, with the same cutoff sequence
for all shapes in K. The sum is locally finite for positive h. -/
def InnerSum (v : Normal) (f : Revolution) (K : Set ℝ) (M : ℝ → Cylinder) :=
  ∃ y : ℝ → Line, ∃ W : ShapeJets, ∃ χ : Line, ∃ θ : Line, ∃ ε : ℕ → ℝ,
    Cut θ 1 ∧ Down ε ∧ StrictAnti ε ∧
    (∀ ρ ∈ K, (M ρ).cutoff = χ ∧ JetRecursion v f ρ (M ρ) (y ρ) W ∧
      ∀ x, ContDiffAt ℝ ∞ (Function.uncurry y) (ρ,x) ∧
        ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => (M z.1).γ z.2) (ρ,x) ∧
        ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => (M z.1).n z.2) (ρ,x) ∧
        ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => (M z.1).a z.2) (ρ,x)) ∧
    (∀ j, ∀ ρ ∈ K, ∀ s, Function.Periodic (W j ρ s) period ∧ ∀ x, ContDiffAt ℝ ∞
      (fun p : ℝ × ℝ × ℝ => W j p.1 p.2.1 p.2.2) (ρ,s,x)) ∧
    (∀ j k : ℕ, ∃ C > 0, ∀ ρ ∈ K, ∀ s x,
      ‖iteratedFDeriv ℝ k (fun p : ℝ × ℝ × ℝ => W j p.1 p.2.1 p.2.2) (ρ,s,x)‖ ≤
        C*(1+|s|)^(j+1)) ∧
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ ρ ∈ K, ∀ z : ℝ, |z| ≤ 2*Rlog h → ∀ x,
      ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ × ℝ =>
        (M p.1).potential p.2.1 p.2.2.1 p.2.2.2) (ρ,h,z,x) ∧
      (M ρ).potential h z x = 2 * (W 0 ρ ((M ρ).a x*z) x +
        ∑' j, scaledTerm M W θ ε j ρ h z x) ∧
      ∀ j : ℕ, ∀ k ≤ j+1,
        ‖iteratedFDeriv ℝ k (fun p : ℝ × ℝ × ℝ × ℝ =>
          scaledTerm M W θ ε j (ρ*Real.exp p.1) (h*Real.exp p.2.1)
            p.2.2.1 p.2.2.2) (0,0,z,x)‖ ≤
              (1/2 : ℝ)^(j+1) * h^(((j : ℝ)+1)/2)

end Corner
