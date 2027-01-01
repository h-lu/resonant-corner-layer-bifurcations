module
public import Resonant.Branches.Coverage

@[expose] public noncomputable section
namespace Corner.Turning
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
variable {f g : Line} {r d e c a b l u x y t : ℝ}

open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne Mixed
variable {N : ℕ} {B : Base N} {U : Family N} {v : Normal} {D : Set (E N)}
    {H : ℕ → ℝ} {J : ℕ → ℕ} {L A₀ h K T p q β : ℝ} {j : ℕ}
    {F : Family N} {W : ℝ × ℝ → Field N} {χ : ScalarChart N}
variable {A θ m : ℝ} {M : ℕ} {φ : Field N}

open Corner.Germ

lemma move_compare (hh : Down H) (m : ℝ) :
    ∀ᶠ i in short H, H i.1 ^ (m+1) ≤ (moveTime H i)^m ∧
      (moveTime H i)^(m+1) ≤ H i.1^m := by
  have ht := flat_zero (short_time hh)
  have hx := ht.rexp.rpow_const (p := m) (Or.inl (Real.exp_pos _).ne')
  have hy := ht.rexp.rpow_const (p := m+1) (Or.inl (Real.exp_pos _).ne')
  have hc := (regime hh).zero.mul hy
  rw [zero_mul] at hc
  have hz := hx.sub (regime hh).zero
  rw [sub_zero] at hz
  filter_upwards [hz.eventually (Ici_mem_nhds (Real.rpow_pos_of_pos (Real.exp_pos _) m)),
    hc.eventually (Iic_mem_nhds zero_lt_one)] with i hi hi'
  have hp := hh.1 i.1
  simp only [moveTime,timeH,Real.mul_rpow hp.le (Real.exp_pos _).le,Real.rpow_add_one hp.ne']
  exact ⟨mul_le_mul_of_nonneg_left (sub_nonneg.mp hi) (Real.rpow_nonneg hp.le _),
    by rw [mul_assoc]; exact mul_le_of_le_one_right (Real.rpow_nonneg hp.le _) hi'⟩

variable {hh : Down H}

lemma capture_rate (hs : Scaled B U hh J (4*K)) (hm : 4*K < m) (hT : T < m) :
    ∀ᶠ i in short H, Captures B U (J i.1) (H i.1) K T m i.2 := by
  filter_upwards [RankOne.Size.recovers hs hm,captures (regime hh) B hT] with i hr hc w hw
  dsimp only
  intro hv he
  refine ⟨hc _ w hv hw,?_⟩
  rw [← to_power (hh.1 _)]
  exact hr w hw _ he

lemma root_rate (hr : Controlled B U hh J K) (hs : Scaled B U hh J (4*K)) (m : ℝ) :
    ∀ᶠ i in short H, SmallRoot B U (J i.1) (H i.1) K m i.2 := by
  obtain ⟨R,hR⟩ := (narrow_iff.mp (RankOne.Size.wave_cost hs (m+1))).exists
  filter_upwards [move_compare hh m,Morse.Rates.finite hr R,boxes_iff.mp hR] with i he hi hw y hy
  have hx := (hi.2 y hy).1
  rw [← to_power (hh.1 _)]
  exact (hw _ hx.le).trans he.1

end Corner.Turning
