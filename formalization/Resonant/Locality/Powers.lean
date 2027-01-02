module
public import Resonant.Smooth.Product

@[expose] public noncomputable section
namespace Corner.Locality
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open MeasureTheory TopologicalSpace Physical Outside
open scoped RealInnerProductSpace
variable {N : ℕ} {d e : Data N} {x y z : E N} {D Ω : Set (E N)} {U V : Family N}
  {v : Normal} {u w f g : Field N} {A B : Coeff N} {i j k n : ℕ} {a b c h r s t : ℝ}
  {ι : Type} {l : Filter ι}


def cross (f g : Field N) (x : E N) : ℝ := ∑ i : Fin N, UC.D i f x * UC.D i g x

lemma mul_dir (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin N) :
    UC.D i (f*g) x = UC.D i f x * g x + f x * UC.D i g x := UC.d_mul i hf hg

lemma prod_lap (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    Lap (f*g) x = Lap f x * g x + f x * Lap g x + 2*cross f g x := by
  unfold cross
  rw [Finset.mul_sum]
  simpa only [mul_assoc] using! Up.lap_product hf hg

lemma pow_dir (hf : DifferentiableAt ℝ f x) (k : ℕ) (i : Fin N) :
    f x * UC.D i (f^k) x = k*(f x)^k*UC.D i f x := by
  induction k with
  | zero =>
    rw [pow_zero,show (1:Field N) = fun _ => 1 from rfl]
    simp [UC.D]
  | succ k ih =>
    rw [pow_succ,pow_succ,mul_dir (hf.pow _) hf,Pi.pow_apply,Nat.cast_succ]
    linear_combination f x * ih

lemma pow_cross (hf : DifferentiableAt ℝ f x) (k : ℕ) (g : Field N) :
    f x * cross (f^k) g x = k*(f x)^k*cross f g x := by
  unfold cross
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc,pow_dir hf, mul_assoc]

lemma pow_lap (hf : ContDiffAt ℝ 2 f x) (k : ℕ) :
    (f x)^2 * Lap (f^k) x =
      (f x)^k*(k*f x*Lap f x + (k:ℝ)*(k-1)*cross f f x) := by
  induction k with
  | zero =>
    rw [pow_zero,show (1:Field N) = fun _ => 1 from rfl]
    simp [Lap,InnerProductSpace.laplacian_const]
  | succ k ih =>
    rw [pow_succ f k,pow_succ (f x) k,prod_lap (f := f^k) (hf.pow _) hf,Pi.pow_apply,Nat.cast_succ]
    linear_combination f x * ih + 2 * f x * pow_cross (hf.differentiableAt (by decide)) k f

def expense (f : Field N) (k : ℕ) (x : E N) :=
  (k:ℝ)*(k+1)*cross f f x - k*f x * Lap f x

lemma expense_cont (hf : ContDiff ℝ 2 f) (k : ℕ) : Continuous (expense f k) := by
  have hc (i : Fin N) : Continuous (UC.D i f) := by
    exact (hf.continuous_fderiv (by decide)).clm_apply continuous_const
  unfold expense cross
  exact (continuous_const.mul (continuous_finsetSum _ fun i _ =>
    (hc i).mul (hc i))).sub ((continuous_const.mul hf.continuous).mul (UC.lap_cont hf))

end Corner.Locality
