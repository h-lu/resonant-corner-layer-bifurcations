module
public import Resonant.Reference.Gate

@[expose] public noncomputable section
namespace Corner.Virial
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
variable {A K c a t s : ℝ} {u z : E N} {D : Set (E N)} {U : Family N}
    {f g φ : Field N} {W : Coeff N} {v : Normal} {X : E N → E N}
open RefBuild Outside
variable {T : Collar d} {χ : Line} {B : ℝ}

structure Mask (χ : Line) (K : ℝ) : Prop extends Gate χ (1/2) 1 where
  large : 2 ≤ K
  bound : ∀ t, |deriv χ t| ≤ K

lemma mask_exists : ∃ χ K, Mask χ K := by
  obtain ⟨χ,hg⟩ := gate_exists (a := 1/2) (b := 1) (by norm_num) (by norm_num)
  have hc : HasCompactSupport χ := by
    apply HasCompactSupport.intro' (isCompact_Icc (a := (-1:ℝ)) (b := 1))
    · exact isClosed_Icc
    intro t ht
    exact hg.out t (le_of_not_gt (fun h => ht (abs_le.mp h.le)))
  obtain ⟨K,hK⟩ := hc.deriv.exists_bound_of_continuous (hg.reg.continuous_deriv (by simp))
  refine ⟨χ,max 2 K,hg,le_max_left ..,fun t => ?_⟩
  exact (Real.norm_eq_abs _).symm.le.trans ((hK t).trans (le_max_right ..))

lemma Mask.pos (hs : Mask χ K) : 0 < K := zero_lt_two.trans_le hs.large

lemma Mask.close (hs : Mask χ K) (t : ℝ) : |χ t-1| ≤ 2*|t| := by
  by_cases ht : |t| ≤ 1/2
  · rw [hs.on t ht,sub_self,abs_zero]; positivity
  rw [abs_of_nonpos (sub_nonpos.mpr (hs.hi _))]
  linarith [hs.lo t]

def factor (χ : Line) (r : ℝ) (t : ℝ) := χ (t/r) * t
def change (χ : Line) (s : ℝ) := χ s + s*deriv χ s

lemma Mask.slope (hs : Mask χ K) (t : ℝ) : |change χ t - 1| ≤ (2+K)*|t| := by
  rw [change,add_sub_right_comm,add_mul]
  exact (abs_add_le ..).trans (add_le_add (hs.close _) (by
    rw [abs_mul,mul_comm]; exact mul_le_mul_of_nonneg_right (hs.bound _) (abs_nonneg _)))

lemma Mask.derivative (hs : Mask χ K) (t r : ℝ) :
    HasDerivAt (factor χ r) (change χ (t/r)) t := by
  have hg := (hs.reg.differentiable (by simp) (t/r)).hasDerivAt.comp t
    ((hasDerivAt_id' t).div_const r)
  convert hg.mul (hasDerivAt_id' t) using 1
  · rfl
  simp only [change,Function.comp_apply]; ring

lemma Mask.factor_le (hs : Mask χ K) (t r : ℝ) : |factor χ r t| ≤ |t| := by
  rw [factor,abs_mul,abs_of_nonneg (hs.lo _)]
  exact mul_le_of_le_one_left (abs_nonneg _) (hs.hi _)

end Corner.Virial
