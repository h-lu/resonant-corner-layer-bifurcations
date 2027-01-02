module
public import Resonant.GridSign.Radius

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

lemma inner_point (hρ : 0 < ρ) (hr : rad ρ n m ≤ R) :
    ∃ i ≥ n, rad ρ i m ≤ R ∧ R < rad ρ i m + (ρ+1) := by
  have hex : ∃ j : ℕ, R < rad ρ (n+j) m :=
    ((grows hρ n m).eventually (eventually_gt_atTop R)).exists
  have hj := Nat.find_spec hex
  cases hi : Nat.find hex with
  | zero => rw [hi,add_zero] at hj; exact (hr.not_gt hj).elim
  | succ k =>
    rw [hi] at hj
    exact ⟨n+k,by omega,not_lt.mp (Nat.find_min hex (m := k) (by omega)),
      hj.trans_le (step hρ (by omega) (by omega) le_rfl (by omega))⟩

lemma outer_point (hρ : 0 < ρ) (hR : 0 < R) (hr : R ≤ rad ρ n m) :
    ∃ i ≤ n, ∃ j ≤ m, R ≤ rad ρ i j ∧ rad ρ i j < R + (ρ+1) := by
  have hex : ∃ k, R ≤ rad ρ (min n k) (min m k) :=
    ⟨max n m,by simpa using hr⟩
  have hj := Nat.find_spec hex
  cases hi : Nat.find hex with
  | zero =>
    have h₀ : rad ρ 0 0 = 0 := by
      have hx := square ρ 0 0
      simp at hx
      exact hx
    simp only [hi,Nat.min_zero,h₀] at hj
    exact (hR.not_ge hj).elim
  | succ k =>
    rw [hi] at hj
    have hl := lt_of_not_ge (Nat.find_min hex (m := k) (by omega))
    exact ⟨_,min_le_left _ _,_,min_le_left _ _,hj,lt_of_le_of_lt
      (step hρ (by omega) (by omega) (by omega) (by omega)) (add_lt_add_left hl _)⟩

lemma ordered (H : Azimuth.Exact v M L h) (hi : i ≤ n) (hj : j ≤ m) (σ : Bool) :
    L h i j σ ≤ L h n m σ := by
  have he : modeIndex i σ ≤ modeIndex n σ := by
    unfold modeIndex
    split_ifs <;> omega
  apply (Azimuth.ordered_le (H.ordered _ j _) (H.ordered _ j _) he).trans
  have hc : (j:ℝ)^2 ≤ (m:ℝ)^2 :=
    pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hj) _
  exact sub_nonneg.mp ((H.shift n m j σ).symm ▸ mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hc))

end Corner.GridSign
