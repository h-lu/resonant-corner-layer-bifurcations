module
public import Resonant.TubeChart.Meridian

@[expose] public noncomputable section
namespace Corner.TubeChart
open Set Filter Topology MeasureTheory JetPull OrthogonalTube
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {N : ℕ} {δ : Data N} {M : Cylinder} {ν : Normal} {U : Family N}
  {Γ : Set (E N)} {Y : ℝ → ℝ → E N} {p q : Slot} {a b c h r s t x y z ρ φ θ : ℝ}
  {W : ℝ → E N} {u v w : E N} {f : Revolution} {g : Placement}


def spin (φ : ℝ) : E 2 →L[ℝ] E 3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => !₂[u 0 * Real.cos φ,u 0 * Real.sin φ,u 1]
      map_add' := fun u v => by ext i; fin_cases i <;> simp [add_mul]
      map_smul' := fun c u => by ext i; fin_cases i <;> simp [mul_assoc] }

lemma spin_apply (u : E 2) (φ) :
    spin φ u = !₂[u 0 * Real.cos φ,u 0 * Real.sin φ,u 1] := rfl

def orbit (φ a : ℝ) : E 3 := !₂[-a*Real.sin φ,a*Real.cos φ,0]

lemma spin_inner (φ) (u v : E 2) : ⟪spin φ u,spin φ v⟫ = ⟪u,v⟫ := by
  simp [spin_apply,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,
    Fin.sum_univ_three,Fin.sum_univ_two]
  linear_combination (u 0 * v 0) * Real.sin_sq_add_cos_sq φ

lemma orbit_perp (φ a) (u : E 2) : ⟪spin φ u,orbit φ a⟫ = 0 := by
  simp [spin_apply,orbit,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_three]
  ring

lemma orbit_inner (φ a) : ⟪orbit φ a,orbit φ a⟫ = a^2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [orbit,dotProduct,Fin.sum_univ_three]
  linear_combination a^2 * Real.sin_sq_add_cos_sq φ

lemma spin_period (u : E 2) : Function.Periodic (fun t => spin t u) period := by
  intro t
  simp [spin_apply,period]

lemma spin_split (u : E 2) (φ : ℝ) : spin φ u =
    (u 0 * Real.cos φ) • (EuclideanSpace.single 0 1 : E 3) +
    (u 0 * Real.sin φ) • EuclideanSpace.single 1 1 + u 1 • EuclideanSpace.single 2 1 := by
  ext i
  fin_cases i <;> simp [spin_apply]

lemma spin_d (u : E 2) (φ : ℝ) : HasDerivAt (fun t => spin t u) (orbit φ (u 0)) φ := by
  have hc := ((Real.hasDerivAt_cos φ).const_mul (u 0)).smul_const (EuclideanSpace.single 0 1 : E 3)
  have hs := ((Real.hasDerivAt_sin φ).const_mul (u 0)).smul_const (EuclideanSpace.single 1 1 : E 3)
  simp_rw [spin_split]
  convert (hc.add hs).add_const (u 1 • EuclideanSpace.single 2 1) using 1
  ext i
  fin_cases i <;> simp [orbit]

lemma spin_smooth {L : Slot → E 2} (hl : ContDiff ℝ ∞ L) :
    ContDiff ℝ ∞ (fun p : Slot => spin p.2.2 (L p)) := by
  have hu := (contDiff_piLp 2).mp hl
  simp_rw [spin_split]
  exact (((hu 0).mul contDiff_snd.snd.cos).smul contDiff_const).add
    (((hu 0).mul contDiff_snd.snd.sin).smul contDiff_const) |>.add ((hu 1).smul contDiff_const)


end Corner.TubeChart
