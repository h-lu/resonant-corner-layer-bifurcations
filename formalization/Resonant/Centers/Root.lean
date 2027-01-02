module
public import Resonant.Centers.Strict

@[expose] public noncomputable section
namespace Corner.Centers
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Crossing
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {F : Bool → Line} {f g : Line} {a b x y h c r s u t C A B ε δ ρ η : ℝ} {n m j i : ℕ}


namespace Passage
variable (hf : Passage f a b ε)
include hf

lemma mid (hg : Passage g a b ε) : Passage (fun t => (f t+g t)/2) a b ε := by
  refine ⟨hf.left,hf.right,hf.ordered,(hf.continuous.add hg.continuous).div_const _,
    fun x hx y hy hxy => div_lt_div_of_pos_right
      (add_lt_add (hf.strict hx hy hxy) (hg.strict hx hy hxy)) (by norm_num),?_,?_⟩
  · intro t ht hu
    exact div_neg_of_neg_of_pos (add_neg (hf.neg t ht hu) (hg.neg t ht hu)) (by norm_num)
  intro t ht hu
  exact div_pos (add_pos (hf.pos t ht hu) (hg.pos t ht hu)) (by norm_num)

lemma inside (ht : t ∈ Ioo 0 ε) (he : f t = 0) : t ∈ Ioo a b :=
  ⟨lt_of_not_ge fun h => (hf.neg _ ht h).ne he,lt_of_not_ge fun h => (hf.pos _ ht h).ne' he⟩

lemma unique : ∃! t, t ∈ Ioo 0 ε ∧ f t = 0 := by
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc hf.ordered.le hf.continuous
    (show (0:ℝ) ∈ Icc (f a) (f b) from
      ⟨(hf.neg a hf.left le_rfl).le,(hf.pos b hf.right le_rfl).le⟩)
  refine ⟨z,⟨Icc_subset_Ioo hf.left.1 hf.right.2 hz,he⟩,?_⟩
  rintro y ⟨hy,hy'⟩
  exact hf.strict.injOn (Ioo_subset_Icc_self (hf.inside hy hy')) hz (hy'.trans he.symm)

lemma relative (hx : 0 < x) (ha : a = (1-η)*x) (hb : b = (1+η)*x) (hη : η ≤ δ)
    (ht : t ∈ Ioo 0 ε) (he : f t = 0) : |t/x-1| ≤ δ := by
  have h := hf.inside ht he
  rw [ha,hb] at h
  rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ hx,div_le_iff₀ hx]
  constructor <;> nlinarith [h.1,h.2]

end Passage

def normFreq (ρ : ℝ) (n m : ℕ) := Real.sqrt ((ρ*n)^2+(m:ℝ)^2)
def reference (A ρ : ℝ) (n m : ℕ) := Real.sqrt A / normFreq ρ n m

lemma freq_sq (ρ : ℝ) (n m : ℕ) : normFreq ρ n m ^ 2 = (ρ*n)^2+(m:ℝ)^2 :=
  Real.sq_sqrt (by positivity)

lemma freq_large (hρ : 0 < ρ) (K : ℝ) :
    ∃ j : ℕ, ∀ n m : ℕ, j ≤ n+m → K < normFreq ρ n m := by
  obtain ⟨j,hj⟩ := exists_nat_gt (max K (K/ρ))
  refine ⟨2*j,fun n m hnm => ?_⟩
  have hh : j ≤ n ∨ j ≤ m := by omega
  rw [normFreq]
  rcases hh with hh | hh
  · refine ((div_lt_iff₀' hρ).mp ((le_max_right ..).trans_lt hj)).trans_le ?_
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hh) hρ.le).trans
      ((Real.le_sqrt (by positivity) (by positivity)).mpr (by nlinarith [sq_nonneg (m:ℝ)]))
  exact ((le_max_left ..).trans_lt hj).trans_le ((Nat.cast_le.mpr hh).trans
    ((Real.le_sqrt (by positivity) (by positivity)).mpr (by nlinarith [sq_nonneg (ρ*n)])))

lemma ref_small (hA : 0 < A) (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ j : ℕ, ∀ n m : ℕ, j ≤ n+m → reference A ρ n m ∈ Ioo 0 ε := by
  obtain ⟨j,hj⟩ := freq_large hρ (Real.sqrt A/ε)
  refine ⟨j,fun n m hnm => ?_⟩
  have hh := hj n m hnm
  have hu : 0 < normFreq ρ n m := lt_trans (by positivity) hh
  exact ⟨div_pos (Real.sqrt_pos.2 hA) hu,(div_lt_iff₀ hu).mpr ((div_lt_iff₀' hε).mp hh)⟩


end Corner.Centers
