module
public import Resonant.SeedSeries.Monomial

@[expose] public noncomputable section
namespace Corner.SeedSeries
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {N n m k l i j : ℕ} {v : Normal} {R U : Family N} {a b c s r t h I : ℝ}
  {x y : E N} {f g u w χ : Line} {p q z : Field N} {O K : Set (E N)}
  {Y Z : E N → Line} {W : Coeff N}
open Shell ShellInvariant
variable {S T P : Field N → Prop} {J : Retraction v}
variable {F : ℕ → Line}

def partialLine (k n : ℕ) (F : ℕ → Line) : Line :=
  ∑ i ∈ Finset.range (n+1), mon (k+1-i) (F i)

def diagonal (k : ℕ) (F : ℕ → Line) : Line := partialLine k (k+1) F

lemma partial_step (k n : ℕ) (F : ℕ → Line) :
    partialLine k (n+1) F = partialLine k n F + mon (k-n) (F (n+1)) := by
  rw [partialLine,partialLine,Finset.sum_range_succ,Nat.add_sub_add_right]

lemma Sequence.zero_line (hf : Sequence v k I F) : partialLine k 0 F = 0 := by
  simp [partialLine,hf.zero]
  ext; simp [mon]

lemma Sequence.partial_reg (hf : Sequence v k I F) (hn : n ≤ k+1) :
    Admissible (partialLine k n F) := by
  induction n with
  | zero => rw [hf.zero_line]; exact Admissible.const 0
  | succ n ih =>
    rw [partial_step]
    exact (ih (by omega)).add ((hf.regular _ hn).mon _)

lemma product_rhs (m : ℕ) (f g : Line) (s : ℝ) :
    s^m * rhs m f g s = slopeTerm (m+1) g s + valueTerm (m+2) f s := by
  simp only [rhs,slopeTerm,valueTerm,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Nat.add_sub_cancel,show m+2-1=m+1 by omega]
  ring

lemma Sequence.telescope (hf : Sequence v k I F) (s : ℝ) (he : m+n = k) :
    A v.lower (partialLine k (n+1) F) s = s^k * (-1/I) -
      slopeTerm m (F (n+1)) s - valueTerm m (F (n+1)) s - valueTerm (m+1) (F n) s := by
  induction n generalizing m with
  | zero =>
    rw [Nat.add_zero] at he
    subst m
    rw [partial_step,hf.zero_line,zero_add,Nat.sub_zero,
      mon_action (hf.regular 1 (by omega)),hf.start,hf.zero]
    simp [valueTerm]
  | succ n ih =>
    have ht : m+n+1 = k := by omega
    have hu := hf.partial_reg (n := n+1) (by omega)
    have hv := hf.regular (n+2) (by omega)
    rw [partial_step k (n+1),show k-(n+1)=m by omega,
      A_add _ (hu.reg.of_le (by simp)) ((hv.mon m).reg.of_le (by simp)),
      ih (show m+1+n = k by omega),mon_action hv,hf.step n m ht,product_rhs]
    ring

theorem Sequence.action (hf : Sequence v k I F) (s : ℝ) :
    A v.lower (diagonal k F) s = s^k * (-1/I) := by
  rw [diagonal,hf.telescope s (show 0+k=k by omega)]
  simp [slopeTerm,valueTerm]

theorem Sequence.identify (hf : Sequence v k I F) (hv : Calibrated v)
    (hu : ContDiff ℝ ∞ u) (hg : PolynomialGrowth u) (he : ∀ s, A v.lower u s = s^k) :
    diagonal k F = fun s => (-1/I)*u s := by
  have hd : Admissible (diagonal k F) := hf.partial_reg le_rfl
  apply NormalODE.unshifted_unique hv.lower hv.no_zero (f := fun s => s^k * (-1/I))
    (hd.reg.of_le (by simp)) hd.poly hf.action
    ((contDiff_const.mul hu).of_le (by simp)) (hg.constant_mul _)
  intro s
  rw [A_coeff,he,mul_comm]

end Corner.SeedSeries
