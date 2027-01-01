module
public import Resonant.Azimuth.Bounds

@[expose] public noncomputable section
namespace Corner.Azimuth
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Crossing Meridian
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {F : Bool → Line} {f g : Line} {a b x y h c r s t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
variable {S : Scale} {P : Strip.Bound S M h} {u : Wave} {l k : ℕ}
open Centers
variable {σ τ : Bool}


lemma square_gap (hi : i < n) : (n:ℝ) ≤ (n:ℝ)^2-(i:ℝ)^2 := by
  have h : (i:ℝ)+1 ≤ n := by exact_mod_cast hi
  nlinarith [mul_nonneg (show (0:ℝ) ≤ n-i-1 by linarith)
    (show (0:ℝ) ≤ n+i by positivity)]

lemma distinct (hd : m ≠ l) :
    1 ≤ |(m:ℝ)^2-(l:ℝ)^2| ∧ (m:ℝ) ≤ |(m:ℝ)^2-(l:ℝ)^2| ∧
      (l:ℝ) ≤ |(m:ℝ)^2-(l:ℝ)^2| := by
  rcases hd.lt_or_gt with h|h
  · rw [abs_sub_comm]
    have hg := (square_gap h).trans (le_abs_self _)
    exact ⟨le_trans (by exact_mod_cast (show 1 ≤ l by omega)) hg,
      le_trans (by exact_mod_cast h.le) hg,hg⟩
  have hg := (square_gap h).trans (le_abs_self _)
  exact ⟨le_trans (by exact_mod_cast (show 1 ≤ m by omega)) hg,hg,
    le_trans (by exact_mod_cast h.le) hg⟩

lemma delta (hh : 0 < h) (he : |energy v M n m h| ≤ C*h^2)
    (he' : |energy v M i l h| ≤ C*h^2) :
    |(m:ℝ)^2-(l:ℝ)^2| ≤ 2*C + M.ρ^2 * |(n:ℝ)^2-(i:ℝ)^2| := by
  have hd : |((m:ℝ)^2-(l:ℝ)^2)+M.ρ^2*((n:ℝ)^2-(i:ℝ)^2)| ≤ 2*C := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hh)
    rw [← abs_of_pos (sq_pos_of_pos hh),← abs_mul,
      show (((m:ℝ)^2-(l:ℝ)^2)+M.ρ^2*((n:ℝ)^2-(i:ℝ)^2))*h^2 =
        energy v M n m h - energy v M i l h by rw [energy_eq,energy_eq,meridianK,meridianK]; ring,
      abs_of_pos (sq_pos_of_pos hh)]
    exact (abs_sub ..).trans ((add_le_add he he').trans (le_of_eq (by ring)))
  have ht := abs_sub (((m:ℝ)^2-(l:ℝ)^2)+M.ρ^2*((n:ℝ)^2-(i:ℝ)^2))
    (M.ρ^2*((n:ℝ)^2-(i:ℝ)^2))
  rw [add_sub_cancel_right,abs_mul,abs_of_nonneg (sq_nonneg M.ρ)] at ht
  exact ht.trans (by gcongr)

lemma bounded_gap (hh : 0 < h) (he : |energy v M n m h| ≤ C*h^2)
    (he' : |energy v M i l h| ≤ C*h^2) (hd : m ≠ l)
    (hj : n = i ∨ n ≤ j ∧ i ≤ j) :
    (m:ℝ) ≤ 2*C + M.ρ^2 * (j:ℝ)^2 := by
  refine (distinct hd).2.1.trans ((delta hh he he').trans ?_)
  have hb : |(n:ℝ)^2-(i:ℝ)^2| ≤ (j:ℝ)^2 := by
    rcases hj with rfl|⟨hn,hi⟩
    · simp
    rw [abs_le]
    constructor
    · linarith [sq_nonneg (n:ℝ),show (i:ℝ)^2 ≤ (j:ℝ)^2 by gcongr]
    linarith [sq_nonneg (i:ℝ),show (n:ℝ)^2 ≤ (j:ℝ)^2 by gcongr]
  gcongr


end Corner.Azimuth
