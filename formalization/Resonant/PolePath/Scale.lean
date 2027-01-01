module
public import Resonant.PolePath.Relative

@[expose] public noncomputable section
namespace Corner.PolePath
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Crossing Centers
open InverseSquare (Roots Expanding inverse)
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g : Line} {a b x y z h c r s t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
  {K : Set ℝ} {U : ℝ → Levels} {σ τ : Bool} {l k d q : ℕ}
  {H : InverseSquare.Family} {S : Meridian.Scale}
variable {E : ℕ → ℕ → Set ℝ} {F : Set ℝ}
open ShapeStrip (Block)
open Away (Regime)
variable {P : Revolution} {G : Block v P} {ι : Type} {R : Regime ι} {N D : ι → ℕ}
  {X Y T : ι → ℝ}
open PoleCount (Double Point Local)
variable {X₁ X₂ : ι → ℝ}
variable (H₀ : Double G K x R N D s σ Y T)

lemma bounded (ht : Tendsto X R.l (𝓝 a)) : ∃ C > 0, ∀ᶠ i in R.l, |X i| ≤ C :=
  ⟨|a|+1,by positivity,ht.abs.eventually (Iic_mem_nhds (lt_add_one _))⟩

lemma height (ht : 0 < t) (hh : 0 < h) (hy : y-x ≠ 0)
    (he : |rate x y h t| ≤ C) : |t-h| ≤ C*|y-x| * h := by
  rw [rate,dilation,abs_div,div_le_iff₀ (abs_pos.mpr hy),
    div_sub_one (pow_ne_zero 2 hh.ne'),abs_div,abs_of_nonneg (sq_nonneg h),
    div_le_iff₀ (by positivity),sq_sub_sq,abs_mul,abs_of_pos (add_pos ht hh),mul_comm (t+h)] at he
  apply le_of_mul_le_mul_right _ hh
  rw [mul_assoc _ h h,← sq]
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ht.le) (abs_nonneg _)).trans he

include H₀

lemma difference : ∃ C > 0, ∀ᶠ i in R.l, |T i-R.h i| ≤ C * |Y i-x| * R.h i := by
  obtain ⟨C,hC,ht⟩ := bounded (rate_limit H₀)
  refine ⟨C,hC,?_⟩
  filter_upwards [R.pos,points H₀,apart H₀,ht] with i hh hi he hu
  exact height hi.2.1 hh he hu

lemma inside_height : ∀ᶠ i in R.l, ∀ h ∈ uIcc (R.h i) (T i),
    R.h i/2 ≤ h ∧ h ≤ 2*R.h i := by
  filter_upwards [R.pos,(ratio_limit H₀).eventually (Icc_mem_nhds
    (by norm_num : (1:ℝ)/2 < 1) one_lt_two)] with i hi he h hh
  have h₁ := (le_div_iff₀ hi).mp he.1
  have h₂ := (div_le_iff₀ hi).mp he.2
  exact ⟨le_trans (le_min (by linarith) (by linarith)) hh.1,
    hh.2.trans (max_le (by linarith) h₂)⟩

lemma stage : ∀ᶠ i in R.l, uIcc x (Y i) ⊆ K := by
  have hi := interval H₀
  obtain ⟨_,a,b,_,rfl⟩ := hi
  filter_upwards [points H₀] with i hi
  exact Icc_subset_Icc (le_min H₀.mem.1 hi.1.1) (max_le H₀.mem.2 hi.1.2)

end Corner.PolePath
