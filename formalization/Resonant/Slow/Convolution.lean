module
public import Resonant.Slow.Drive

@[expose] public noncomputable section
namespace Corner.Slow
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 400000
open Physical Outside NormalODE RefBuild
variable {N : ℕ} {d : Data N} {D K O S : Set (E N)} {v : Normal} {U V : Family N}
  {x y z : E N} {ψ f g : Field N} {χ η w : Line} {a b c r s t h C ε : ℝ}
  {H l : ℕ → ℝ} {Ψ : ℕ → Field N} {L γ ρ d₀ J₂ : ℝ}
  {p : Pulses N} {T : Collar d} {i k n j : ℕ} {m : ℤ}
  {W Y : Coeff N} {F G Z₀ : E N → Line} {M : Annulus.Frame d D ρ}
variable {B Z₁ : Coeff N}

open Finset
variable {u z v₀ a₀ b₀ c₀ : ℕ → ℝ}

def convolution (u z : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range (n+1), u i * z (n-i)

def high (n : ℕ) (h : ℝ) (u z : ℕ → ℝ) :=
  ∑ i ∈ range (n+1), ∑ j ∈ range (n+1),
    if n < i+j then h^(i+j-(n+1)) * (u i * z j) else 0

lemma diagonals (hk : k ≤ n) (u z : ℕ → ℝ) :
    (∑ i ∈ range (n+1), ∑ j ∈ range (n+1), if i+j = k then u i * z j else 0) =
      convolution u z k := by
  refine Eq.trans (b := ∑ i ∈ range (n+1), if i ≤ k then u i * z (k-i) else 0)
    (sum_congr rfl ?_) ?_
  · intro i _
    by_cases hi : i ≤ k
    · rw [ite_eq_left hi,sum_eq_single_of_mem (k-i) (Finset.mem_range.mpr (by omega))]
      · rw [ite_eq_left (by omega)]
      intro j _ hj
      rw [ite_eq_right (by omega)]
    rw [ite_eq_right hi]
    exact sum_eq_zero fun j _ => ite_eq_right (by omega)
  rw [← sum_filter,convolution]
  congr 1
  ext
  simp only [mem_filter,Finset.mem_range]
  omega

lemma collect (n : ℕ) (h : ℝ) (u z : ℕ → ℝ) :
    trunc n h (convolution u z) =
      ∑ i ∈ range (n+1), ∑ j ∈ range (n+1),
        if i+j ≤ n then h^(i+j) * (u i * z j) else 0 := by
  let s := range (n+1)
  have ht (i j : ℕ) :
      (if i+j ≤ n then h^(i+j) * (u i * z j) else 0) =
        ∑ k ∈ s, h^k * (if i+j = k then u i * z j else 0) := by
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
  rw [diagonals (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]

lemma product (n : ℕ) (h : ℝ) (u z : ℕ → ℝ) :
    trunc n h u * trunc n h z = trunc n h (convolution u z) + h^(n+1)*high n h u z := by
  rw [collect,high,trunc,trunc,sum_mul,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases hl : i+j ≤ n
  · rw [ite_eq_left hl,ite_eq_right (not_lt.mpr hl),pow_add]
    ring
  rw [ite_eq_right hl,ite_eq_left (lt_of_not_ge hl),zero_add,← mul_assoc (h^(n+1)),
    ← pow_add,Nat.add_sub_of_le (by omega),pow_add]
  ring

lemma identity (he : convolution u z + convolution u z - a₀ =
    v₀ + delay b₀ + delay (delay c₀)) (n : ℕ) (h : ℝ) :
    2 * trunc n h u * trunc n h z - trunc n h a₀ -
      h*trunc n h b₀ - h^2*trunc n h c₀ - trunc n h v₀ =
    h^(n+1) * (2*high n h u z - b₀ n - delay c₀ n - h*c₀ n) := by
  have hi := congrArg (trunc n h) he
  rw [trunc_sub,trunc_add,trunc_add,trunc_add] at hi
  rw [mul_assoc,product]
  linarith only [hi,trunc_delay n h b₀,trunc_delay n h (delay c₀),
    congrArg (h * ·) (trunc_delay n h c₀)]


end Corner.Slow
