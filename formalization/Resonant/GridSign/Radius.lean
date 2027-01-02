module
public import Resonant.ModeRank.Grid

@[expose] public noncomputable section
namespace Corner.GridSign
open Set Filter Topology MeasureTheory
open scoped Classical ContDiff
set_option autoImplicit false
set_option maxHeartbeats 420000
open Centers (admissible)
open ModeRank (level grid Listed)
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {n m i j k : ℕ} {σ τ : Bool} {z : ℤ × ℤ}
  {h ρ a b c t u x y r s A C K D R ε : ℝ}

def point (ρ : ℝ) (z : ℤ × ℤ) : ℂ := ⟨ρ*z.1,z.2⟩

def rad (ρ : ℝ) (n m : ℕ) := ‖point ρ (n,m)‖

lemma nonneg (ρ : ℝ) (n m : ℕ) : 0 ≤ rad ρ n m := norm_nonneg _

lemma square (ρ : ℝ) (n m : ℕ) : rad ρ n m ^ 2 = (ρ*n)^2 + (m:ℝ)^2 := by
  simp [rad,point,Complex.norm_eq_sqrt_sq_add_sq]
  exact Real.sq_sqrt (by positivity)

lemma signed (ρ : ℝ) (z : ℤ × ℤ) : rad ρ z.1.natAbs z.2.natAbs = ‖point ρ z‖ := by
  apply (sq_eq_sq₀ (nonneg _ _ _) (norm_nonneg _)).mp
  simp [square,point,Complex.norm_eq_sqrt_sq_add_sq,mul_pow]
  exact (Real.sq_sqrt (by positivity)).symm

lemma steps (ρ : ℝ) (z w : ℂ) (hx : |z.re-w.re| ≤ ρ) (hy : |z.im-w.im| ≤ 1) :
    ‖z‖ ≤ ‖w‖ + (ρ+1) := by
  have ht := Complex.norm_le_abs_re_add_abs_im (z-w)
  rw [Complex.sub_re,Complex.sub_im] at ht
  linarith [(abs_le.mp (abs_norm_sub_norm_le z w)).2]

lemma step (hρ : 0 < ρ) (hi : n ≤ i) (hi' : i ≤ n+1) (hj : m ≤ j) (hj' : j ≤ m+1) :
    rad ρ i j ≤ rad ρ n m + (ρ+1) := by
  apply steps
  · simp only [point,Int.cast_natCast]
    rw [← mul_sub,abs_mul,abs_of_pos hρ,abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hi))]
    exact mul_le_of_le_one_right hρ.le (by exact sub_le_iff_le_add'.mpr (by exact_mod_cast hi'))
  simp only [point,Int.cast_natCast]
  rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hj))]
  exact sub_le_iff_le_add'.mpr (by exact_mod_cast hj')

lemma grows (hρ : 0 < ρ) (n m : ℕ) :
    Tendsto (fun i : ℕ => rad ρ (n+i) m) atTop atTop := by
  apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop.const_mul_atTop hρ)
  intro i
  refine le_trans ?_ (Complex.re_le_norm _)
  simp only [point,Int.cast_natCast,Int.cast_add,Nat.cast_add]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Nat.cast_nonneg _)) hρ.le

end Corner.GridSign
