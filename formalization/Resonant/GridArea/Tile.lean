module
public import Resonant.GridSign.Signs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public noncomputable section
namespace Corner.GridArea
open Set Filter Topology MeasureTheory
open scoped Classical ContDiff
set_option autoImplicit false
set_option maxHeartbeats 420000
open Centers (admissible)
open ModeRank (level grid Listed)
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {n m i j k : ℕ} {σ τ : Bool} {z : ℤ × ℤ}
  {h ρ a b c t u x y r s A C K D R ε : ℝ}
open GridSign (Shell point)
open Metric
open scoped Real ENNReal
variable {X : Type} [NormedAddCommGroup X] [MeasureSpace X] [BorelSpace X]
  {f : ℝ → ℝ} {i₀ j₀ : ℤ} {w : ℤ × ℤ}

structure Tile (M : Cylinder) (X : Type) [NormedAddCommGroup X] [MeasureSpace X]
    [BorelSpace X] (f : ℝ → ℝ) where
  cell : ℤ × ℤ → Set X
  meas : ∀ z, MeasurableSet (cell z)
  mass : ∀ z, volume (cell z) = ENNReal.ofReal M.ρ
  disjoint : ∀ z w, admissible M z.2.natAbs → admissible M w.2.natAbs →
    z ≠ w → Disjoint (cell z) (cell w)
  close : ∀ z, admissible M z.2.natAbs → ∀ x ∈ cell z, |‖x‖ - ‖point M.ρ z‖| ≤ M.ρ+1
  cover : ∀ x, ∃ z, admissible M z.2.natAbs ∧ x ∈ cell z
  size : ∀ r ≥ 0, volume (ball (0:X) r) = ENNReal.ofReal (f r)

def side (ρ : ℝ) (i : ℤ) := Ico (ρ*i) (ρ*(i+1))

lemma length (ρ : ℝ) (i : ℤ) : volume (side ρ i) = ENNReal.ofReal ρ := by
  rw [side,Real.volume_Ico,show ρ*((i:ℝ)+1)-ρ*i = ρ by ring]

lemma index (hρ : 0 < ρ) (hx : x ∈ side ρ i₀) : ⌊x/ρ⌋ = i₀ :=
  Int.floor_eq_iff.mpr ⟨(le_div_iff₀' hρ).mpr hx.1,(div_lt_iff₀' hρ).mpr hx.2⟩

lemma locate (hρ : 0 < ρ) (x : ℝ) : x ∈ side ρ ⌊x/ρ⌋ :=
  ⟨(le_div_iff₀' hρ).mp (Int.floor_le _),(div_lt_iff₀' hρ).mp (Int.lt_floor_add_one _)⟩

lemma dist_le (hx : x ∈ side ρ i₀) : |x-ρ*i₀| ≤ ρ := by
  rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
  linarith [hx.2]

lemma plane_zero (ht : M.toroidal = false) (hz : admissible M z.2.natAbs) : z.2 = 0 := by
  rcases hz with h|h
  · rw [ht] at h; contradiction
  exact Int.natAbs_eq_zero.mp h

def plane (hρ : 0 < M.ρ) (ht : M.toroidal = false) : Tile M ℝ (fun r => 2*r) where
  cell z := side M.ρ z.1
  meas _ := measurableSet_Ico
  mass _ := length _ _
  disjoint z w hz hw hne := Set.disjoint_left.mpr fun x hx hy =>
    hne (Prod.ext ((index hρ hx).symm.trans (index hρ hy))
      ((plane_zero ht hz).trans (plane_zero ht hw).symm))
  close z hz x hx := by
    have he : point M.ρ z = (↑(M.ρ*z.1:ℝ) : ℂ) := by
      apply Complex.ext <;> simp [point,plane_zero ht hz]
    rw [he,Complex.norm_real]
    exact (abs_norm_sub_norm_le _ _).trans
      (by rw [Real.norm_eq_abs]; exact (dist_le hx).trans (by linarith))
  cover x := ⟨(⌊x/M.ρ⌋,0),.inr rfl,locate hρ x⟩
  size _ _ := Real.volume_ball _ _

def rect (ρ : ℝ) (z : ℤ × ℤ) := side ρ z.1 ×ˢ side 1 z.2

def torus (hρ : 0 < M.ρ) (ht : M.toroidal = true) : Tile M ℂ (fun r => π*r^2) where
  cell z := Complex.measurableEquivRealProd ⁻¹' rect M.ρ z
  meas _ := Complex.measurableEquivRealProd.measurable (measurableSet_Ico.prod measurableSet_Ico)
  mass z := by
    rw [Complex.volume_preserving_equiv_real_prod.measure_preimage
      (show MeasurableSet (rect M.ρ z) from measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet]
    rw [rect,Measure.volume_eq_prod,Measure.prod_prod,length,length,ENNReal.ofReal_one,mul_one]
  disjoint z w _ _ hne := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hne (Prod.ext ((index hρ hx.1).symm.trans (index hρ hy.1))
      ((index one_pos hx.2).symm.trans (index one_pos hy.2)))
  close z _ x hx := by
    apply (abs_norm_sub_norm_le _ _).trans
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    have hh : |x.im - (z.2:ℝ)| ≤ 1 := by
      simpa only [one_mul] using dist_le (x := x.im) (i₀ := z.2) (ρ := 1) hx.2
    exact add_le_add (dist_le hx.1) hh
  cover x := ⟨(⌊x.re/M.ρ⌋,⌊x.im/1⌋),.inl ht,locate hρ x.re,locate one_pos x.im⟩
  size r hr := by
    rw [Complex.volume_ball,mul_comm π,ENNReal.ofReal_mul (sq_nonneg r),ENNReal.ofReal_pow hr]
    simp [← NNReal.coe_real_pi]

end Corner.GridArea
