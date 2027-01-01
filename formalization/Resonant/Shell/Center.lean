module
public import Resonant.Shell.Seed
public import Resonant.Locality.Isolated
public import Resonant.Isolate.Sequence

@[expose] public noncomputable section
namespace Corner.Shell
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {N l k n : ℕ} {v : Normal} {d e : Data N} {x y z : E N} {p q : Field N}
  {U R V : Family N} {a b c h r s t L A I : ℝ} {χ : Line} {H : ℕ → ℝ}
open Physical Nonlinear Folds Reduce Away Crossing Isolate RankOne Locality
variable {B B' : Base N} {D : Set (E N)} {J : ℕ → ℕ} {P Q : ℝ}

lemma power_margin (hh : Down H) (hp : P < L) (hc : 0 < c) :
    ∀ᶠ i in atTop, 2*H i^L ≤ c*H i^P := by
  filter_upwards [(rpow_down hh (sub_pos.mpr hp)).eventually
    (Iic_mem_nhds (half_pos hc))] with i hi
  have h₁ : 2*H i^(L-P) ≤ c := by change H i^(L-P) ≤ c/2 at hi; linarith
  rw [show H i^L = H i^(L-P) * H i^P by
    rw [← Real.rpow_add (hh.1 i),sub_add_cancel],← mul_assoc]
  exact mul_le_mul_of_nonneg_right h₁ (Real.rpow_nonneg (hh.1 i).le _)

lemma zero_index (hr : At B U h) (hi : Inertia B.d h (U h) n 1) :
    ∀ j, hr.spectrum.val j = 0 ↔ j = n := by
  obtain ⟨i,he⟩ := one_index hr.spectrum hi.2
  have h₀ := (he i).mpr rfl
  have ht : hr.spectrum.val ⁻¹' Iio 0 = Iio i := by
    ext j
    change hr.spectrum.val j < 0 ↔ j < i
    constructor
    · intro hj
      exact lt_of_not_ge fun hji => hj.not_ge (h₀ ▸ hr.spectrum.spec.mono hji)
    intro hj
    exact lt_of_le_of_ne ((hr.spectrum.spec.mono hj.le).trans_eq h₀) (mt (he j).mp hj.ne)
  have hn := hr.spectrum.count (bddAbove_Iio (a := 0))
  rw [ht] at hn
  have hh : i = n := by simpa using hn.unique hi.1
  exact hh ▸ he

def Center (d : Data N) (U : Family N) (H : ℕ → ℝ) (J : ℕ → ℕ) (P Q c : ℝ) :=
  ∀ᶠ i in atTop, Inertia d (H i) (U (H i)) (J i) 1 ∧
    (∀ b, Level d (H i) (U (H i)) b → b ≠ 0 → c*H i^P ≤ |b|) ∧
    ∃ ψ, Mode d (H i) (U (H i)) 0 ψ ∧ 2*H i^Q ≤ cube d ψ

lemma positioned (hr : SmoothN B.d U) (hh : Down H) (hc : 0 < c)
    (hp : P < L) (hz : Center B.d U H J P Q c) :
    ∃ Y : ℕ → Field N, ∀ᶠ i in atTop, Anchor B U (H i) L Q (J i) 0 (Y i) := by
  apply select_eventually
  filter_upwards [hz,regular_at B hr hh,power_margin hh hp hc] with i hi hr hm
  obtain ⟨ht,hg,ψ,hψ,hu⟩ := hi
  have he := zero_index hr ht
  refine ⟨ψ,hr,(hr.level _).trans ((he _).mpr rfl),hψ,?_,fun j hj => ?_,hu⟩
  · rw [abs_zero]; exact div_pos (Real.rpow_pos_of_pos (hh.1 i) _) (by norm_num)
  exact hm.trans (hg _ (hr.ordered j).1 (by rw [hr.level]; exact mt (he j).mp hj))

end Corner.Shell
