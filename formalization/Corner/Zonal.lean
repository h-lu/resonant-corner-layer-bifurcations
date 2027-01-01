module
public import Corner.Sphere

@[expose] public noncomputable section
namespace Corner
open Set Filter MeasureTheory Topology
open scoped ContDiff Classical InnerProductSpace
set_option autoImplicit false
variable {N : ℕ}

/-- The body of Splitting with the two references and all-degree sequence
exposed. The universal implication below applies to these very witnesses. -/
def ZonalWitness (v : Normal) (N k : ℕ) (I : ℝ) (χ : Line)
    (U R : Family N) (H : ℕ → ℝ) :=
  let d := (shell N).mean (seed N k I χ)
  Reference v d d.surface U ∧
    Reference v (shell N) (sphere N) R ∧
    (∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ x ∈ d.closed, ∀ y ∈ d.closed, ‖x‖ = ‖y‖ → R h x = R h y) ∧
    Down H ∧ StrictAnti H ∧ ∃ c > 0, ∃ C > 0, ∀ᶠ l in atTop,
      let h := H l
      |h - Real.sqrt v.a / Real.sqrt (AngularEnergy N l)| ≤ C/(l : ℝ)^3 ∧
      Inertia d h (U h) (offset N l) 1 ∧
      (∀ b, Level d h (U h) b → b ≠ 0 → c*h^(k+3) ≤ |b|) ∧
      ∃ ψ Y z, Mode d h (U h) 0 ψ ∧ Zonal N l Y ∧ LowestRadial R h Y z ∧
        norm₂ d (ψ-z) ≤ C*h^k ∧ (Even l → 2*h^(3*(N-1)) ≤ cube d ψ)

/-- Pass to the entire even tail of the given H. The tail may depend on
the physical realization and the actual reference. Only later can the
prescription take its subsequence. -/
def ZonalTransfer (v : Normal) (N k : ℕ) (I : ℝ) (χ : Line) :=
  ∀ U R H, ZonalWitness v N k I χ U R H →
    ∀ d : Data N, Geometry d → SphereJets v d k I χ →
    ∀ V, Reference v d (sphere N) V →
      let L := (k : ℝ)+4
      let base := (shell N).mean (seed N k I χ)
      ∃ l₀ : ℕ, 0 < l₀ ∧ Even l₀ ∧
        let l := fun j : ℕ => l₀+2*j
        let h := H ∘ l
        Degrees h l ∧ Isolated d V h L (3*((N-1 : ℕ) : ℝ)+1) 2 ∧
        (∀ j, Inertia base (h j) (U (h j)) (offset N (l j)) 1 ∧
          Count d (h j) (V (h j)) (Iio (-((h j)^L))) (offset N (l j))) ∧
        (∃ C > 0, ∀ j, |h j - Real.sqrt v.a / Real.sqrt (AngularEnergy N (l j))| ≤
          C/(l j : ℝ)^3) ∧ ∀ y ∈ sphere N, alpha v d y = v.a

end Corner
