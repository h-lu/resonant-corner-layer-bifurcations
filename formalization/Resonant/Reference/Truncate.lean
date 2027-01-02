module
public import Resonant.Reference.Recursion

@[expose] public noncomputable section
namespace Corner.RefBuild
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open Finset
variable {i j k n : ℕ} {w u v : ℕ → ℝ}


def trunc (n : ℕ) (h : ℝ) (w : ℕ → ℝ) := ∑ i ∈ range (n+1), h^i * w i
def conv (w : ℕ → ℝ) (k : ℕ) := ∑ i ∈ range (k+1), w i * w (k-i)
def delay (w : ℕ → ℝ) (k : ℕ) := if k = 0 then 0 else w (k-1)
def top (n : ℕ) (h : ℝ) (w : ℕ → ℝ) :=
  ∑ i ∈ range (n+1), ∑ j ∈ range (n+1),
    if n < i+j then h^(i+j-(n+1)) * w i * w j else 0

lemma conv_diag (hk : k ≤ n) (w : ℕ → ℝ) :
    (∑ i ∈ range (n+1), ∑ j ∈ range (n+1), if i+j = k then w i * w j else 0) = conv w k := by
  rw [conv]
  refine Eq.trans (b := ∑ i ∈ range (n+1), if i ≤ k then w i * w (k-i) else 0)
    (sum_congr rfl ?_) ?_
  · intro i _
    by_cases hi : i ≤ k
    · rw [ite_eq_left hi,sum_eq_single_of_mem (k-i) (Finset.mem_range.mpr (by omega))]
      · rw [ite_eq_left (by omega)]
      intro j _ hj
      rw [ite_eq_right (by omega)]
    rw [ite_eq_right hi]
    exact sum_eq_zero fun j _ => ite_eq_right (by omega)
  rw [← sum_filter]
  congr 1
  ext
  simp only [mem_filter,Finset.mem_range]
  omega

lemma trunc_conv (n : ℕ) (h : ℝ) (w : ℕ → ℝ) :
    trunc n h (conv w) =
      ∑ i ∈ range (n+1), ∑ j ∈ range (n+1),
        if i+j ≤ n then h^(i+j) * (w i * w j) else 0 := by
  let s := range (n+1)
  have ht (i j : ℕ) :
      (if i+j ≤ n then h^(i+j) * (w i * w j) else 0) =
        ∑ k ∈ s, h^k * (if i+j = k then w i * w j else 0) := by
    simp [s,mul_ite,Finset.mem_range]
  simp_rw [ht]
  conv_rhs =>
    arg 2
    ext i
    rw [sum_comm]
  rw [sum_comm]
  unfold trunc s
  refine sum_congr rfl fun k hk => ?_
  simp_rw [← mul_sum]
  rw [conv_diag (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]

lemma trunc_sq (n : ℕ) (h : ℝ) (w : ℕ → ℝ) :
    (trunc n h w)^2 = trunc n h (conv w) + h^(n+1)*top n h w := by
  rw [trunc_conv,sq,top,trunc,sum_mul,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases hl : i+j ≤ n
  · rw [ite_eq_left hl,ite_eq_right (not_lt.mpr hl),pow_add]
    ring
  rw [ite_eq_right hl,ite_eq_left (lt_of_not_ge hl),zero_add,← mul_assoc (h^(n+1)),← mul_assoc (h^(n+1)),
    ← pow_add,Nat.add_sub_of_le (by omega),pow_add]
  ring


lemma conv_succ (k : ℕ) (w : ℕ → ℝ) :
    conv w (k+1) = 2 * w 0 * w (k+1) + cross w k := by
  rw [conv,sum_range_succ,sum_range_succ',cross]
  simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_self,Nat.sub_zero]
  ring

lemma trunc_delay (n : ℕ) (h : ℝ) (w : ℕ → ℝ) :
    h * trunc n h w = trunc n h (delay w) + h^(n+1)*w n := by
  rw [trunc,trunc,sum_range_succ' (fun i => h^i*delay w i),sum_range_succ,mul_add,mul_sum]
  simp only [delay,Nat.succ_ne_zero,ite_false,ite_true,Nat.add_sub_cancel,mul_zero,add_zero,
    pow_succ',mul_assoc]

def initial (r : ℝ) (j : ℕ) : ℝ := if j = 0 then r else 0

lemma trunc_initial (n : ℕ) (h r : ℝ) : trunc n h (initial r) = r := by
  simp [trunc,initial,mul_ite]

lemma trunc_add (n : ℕ) (h : ℝ) (w v : ℕ → ℝ) :
    trunc n h (w+v) = trunc n h w + trunc n h v := by
  simp [trunc,mul_add,sum_add_distrib]

lemma trunc_sub (n : ℕ) (h : ℝ) (w v : ℕ → ℝ) :
    trunc n h (w-v) = trunc n h w - trunc n h v := by
  simp [trunc,mul_sub,sum_sub_distrib]

lemma trunc_scale (n : ℕ) (h a : ℝ) (w : ℕ → ℝ) :
    trunc n h (fun i => a*w i) = a * trunc n h w := by
  rw [trunc,trunc,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm ..

lemma residual_identity {a b c w : ℕ → ℝ} {r : ℝ}
    (he : conv w - a = initial r + delay b + delay (delay c)) (n : ℕ) (h : ℝ) :
    (trunc n h w)^2 - trunc n h a - r - h*trunc n h b - h^2*trunc n h c =
    h^(n+1) * (top n h w - b n - delay c n - h*c n) := by
  have hi := congrArg (trunc n h) he
  rw [trunc_sub,trunc_add,trunc_add,trunc_initial] at hi
  rw [trunc_sq]
  linarith only [hi,trunc_delay n h b,trunc_delay n h (delay c),
    congrArg (h * ·) (trunc_delay n h c)]

end Corner.RefBuild
