module
public import Corner.Sphere
public import Corner.Separation
public import Corner.Tori

/-! Statement-stage Challenge. Every theorem body is an intentional proof hole. -/
public section
namespace Corner
open Set Filter MeasureTheory Topology
open scoped ContDiff Classical
set_option autoImplicit false

/-- Theorem 1.2. The normal calibration and the complete family are conclusions. -/
theorem prescribedShell (N : ℕ) (hN : 3 ≤ N) (U : Set (Field N)) (hU : Near (shell N) 0 U) :
    ∃ v : Normal, Calibrated v ∧ ShellFamily v N U := by
  sorry

/-- Theorem 1.3 (plane) and Theorem 12.4 for a connected curve. -/
theorem planePersistence (d : Data 2) (hd : Geometry d) :
    ∃ v : Normal, Calibrated v ∧ PlaneResults v d := by
  sorry

/-- Theorem 1.3 (revolution tori), Corollary 12.2 and Theorem 12.4.
The full-measure sets are chosen before any of the physical realizations. -/
theorem torusPersistence : ∃ v : Normal, Calibrated v ∧ TorusTheorems v := by
  sorry

/-- Corollary 12.3, including full-space inertia for the invariant lift. -/
theorem invariantLifts (j : ℕ) (hj : 1 ≤ j) :
    ∃ v : Normal, Calibrated v ∧
      (∀ d : Data 2, Geometry d → HalfSpace d → Lifted v d j) ∧
      (∀ f, TorusFamily f → (∀ ρ ∈ f.I, ∀ t, 0 < f.γ ρ t 1) → LiftShapes v f j) := by
  sorry

variable {N : ℕ}

/-- Theorem 5.1, with a common open set and a separate power-gap count. -/
theorem awayFromResonance (d : Data N) (hd : Geometry d) :
    StrongUpper d ∧ ∃ v : Normal, Calibrated v ∧ (∃ R, References v d R) ∧
      ∀ R, References v d R → GoodSet d R ∧ PowerTest d R := by
  sorry

/-- Corollary 5.2, without any gap assumption. -/
theorem indexOneOutside (d : Data N) (hd : Geometry d) (hN : N ≤ 5) :
    OneOutside d := by
  sorry

/-- Theorem 7.1 and Corollary 7.5. Hypothesis (7.1) is tested on the original
reference field, before either a subsequence or any codes are chosen. -/
theorem prescribeFromMode (v : Normal) (hv : Calibrated v) (d : Data N) (hd : Geometry d)
    (D : Set (E N)) (hD : Label d D) (hne : D.Nonempty) (U : Family N)
    (hU : Reference v d D U) (H : ℕ → ℝ) (L γ : ℝ) (hmode : Isolated d U H L γ 2) :
    Control v d D U H L := by
  sorry

/-- Corollary 8.3 and the full sequence clause of Theorem 9.1. -/
theorem arbitraryExterior (v : Normal) (hv : Calibrated v) (d : Data N)
    (hd : Geometry d) (hN : 3 ≤ N) (k : ℕ) (I : ℝ) (χ : Line)
    (hjet : SphereJets v d k I χ) : SphericalExtension v d k I χ := by
  sorry

/-- Theorem 9.1. The given centers are retained in full. -/
theorem genericMeans (v : Normal) (hv : Calibrated v) (d : Data N) (hd : Geometry d)
    (D : Set (E N)) (hD : Label d D) (hne : D.Nonempty) (U : Family N)
    (hU : Reference v d D U) (H : ℕ → ℝ) (L γ : ℝ) (hmode : Isolated d U H L γ 2)
    (r : ℝ) (hr : r ∈ Ioo 0 d.r₀) : Typical d D U H L r := by
  sorry

/-- Lemma 12.6, stated for all solutions in every dimension N ≥ 2. -/
theorem genericOffInterface (d : Data N) (hd : Geometry d)
    (K : Set (E N)) (hK : TestBall d K) :
    Generic d (Changes d K) (fun g => SimpleFolds (d.perturb g)) := by
  sorry

/-- Theorem 5.3. Positive powers below m₀ need not exceed d. -/
theorem exactReduction (v : Normal) (hv : Calibrated v) (d : Data N) (hd : Geometry d)
    (D : Set (E N)) (hD : Label d D) (hne : D.Nonempty) (U : Family N)
    (hU : Reference v d D U) (B : ℝ) (hB : 0 < B) (M : ℕ) (θ : ℝ) (ho : Orders M θ)
    (L : ℝ) (hL : 0 < L) (hm : L < m₀ M θ) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ReductionAt d D U B M θ L h := by
  sorry

/-- Theorem 6.1 and Lemma 6.2. The same scale gives the observed separation,
the off-root continuation and the conditional first data derivative bounds. -/
theorem singleMode (v : Normal) (hv : Calibrated v) (d : Data N) (hd : Geometry d)
    (D : Set (E N)) (hD : Label d D) (hne : D.Nonempty) (U : Family N)
    (hU : Reference v d D U) (H : ℕ → ℝ) (L A₀ : ℝ)
    (hmode : Isolated d U H L A₀ 1) : JointScalarReduction d D U H L A₀ := by
  sorry

end Corner
