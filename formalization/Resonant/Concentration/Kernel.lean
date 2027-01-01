module
public import Corner.Basic

@[expose] public noncomputable section
namespace Corner.Concentration
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
variable {n : ℕ} {z u w : E N} {a b M R K L t ε : ℝ} {S : Set (E N)}
    {f g φ : Field N} {U : Family N}

def cost (N : ℕ) (r : ℝ) := (1+r^2)^(N+1)
def price (z : E N) := cost N ‖z‖
def kernel (z : E N) := (price z ^ 2)⁻¹
def offset (h : ℝ) (y x : E N) := h⁻¹ • (x-y)

lemma cost_pos (N : ℕ) (r : ℝ) : 0 < cost N r := by unfold cost; positivity
lemma price_pos (z : E N) : 0 < price z := cost_pos ..
lemma kernel_pos (z : E N) : 0 < kernel z := inv_pos.mpr (pow_pos (price_pos _) _)
lemma price_cont : Continuous (price (N := N)) := by unfold price cost; fun_prop
lemma kernel_cont : Continuous (kernel (N := N)) :=
  (price_cont.pow 2).inv₀ fun z => pow_ne_zero _ (price_pos z).ne'

lemma kernel_int (N : ℕ) : Integrable (kernel (N := N)) := by
  have hn : (Module.finrank ℝ (E N) : ℝ) < (↑(N+1:ℕ):ℝ)*2*2 := by
    simp [E]; linarith
  have he := integrable_rpow_neg_one_add_norm_sq (μ := volume) hn
  refine he.congr (Eventually.of_forall fun z => ?_)
  dsimp only [kernel,price,cost]
  rw [show -((↑(N+1:ℕ):ℝ)*2*2)/2 = -((↑(N+1:ℕ):ℝ)*2) by ring,
    Real.rpow_neg (by positivity),Real.rpow_mul (by positivity),Real.rpow_natCast,Real.rpow_two]

lemma price_zero : price (0:E N) = 1 := by simp [price,cost]
lemma price_ge (z : E N) : 1 ≤ price z :=
  one_le_pow₀ (le_add_of_nonneg_right (sq_nonneg _))

lemma price_le (hz : ‖z‖ ≤ R) : price z ≤ cost N R :=
  pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 1+‖z‖^2)
    (add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) hz 2)) _

lemma price_add (z u : E N) : price (z+u) ≤ cost N 1 * price z * price u := by
  have hb : 1+‖z+u‖^2 ≤ (1+(1:ℝ)^2)*(1+‖z‖^2)*(1+‖u‖^2) := by
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le z u) 2,
      sq_nonneg (‖z‖ - ‖u‖),mul_nonneg (sq_nonneg ‖z‖) (sq_nonneg ‖u‖)]
  unfold price cost
  rw [← mul_pow,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hb _

lemma price_step (hz : ‖z‖ ≤ R) (u : E N) :
    price (u+z) ≤ (cost N 1 * cost N R) * price u := by
  rw [add_comm]
  exact (price_add z u).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (price_le hz) (cost_pos _ _).le) (price_pos _).le)

lemma back (hh : 0 < h) (x y : E N) : y + h • offset h y x = x := by
  rw [offset,smul_inv_smul₀ hh.ne',add_sub_cancel]

lemma step (hh : 0 < h) (x y z : E N) :
    offset h y (x+h • z) = offset h y x + z := by
  rw [offset,offset,add_sub_right_comm,smul_add,inv_smul_smul₀ hh.ne']

lemma translate (hh : 0 < h) (x y z : E N) :
    y + h • (offset h y x + z) = x + h • z := by
  rw [smul_add,← add_assoc,back hh]

end Corner.Concentration
