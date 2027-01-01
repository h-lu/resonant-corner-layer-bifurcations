module
public import Resonant.Homogeneous.Dimension

@[expose] public noncomputable section
namespace Corner.Homogeneous
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {N l k n : ℕ} {v : Normal} {d e : Data N} {x y z : E N} {p q : Field N}
  {U R V : Family N} {a b c h r s t L A I : ℝ} {χ : Line} {H : ℕ → ℝ}
open Harmonic ShellPolar
variable {w : E N} {m i j : ℕ} {F G : Field N}

open Flatten Shell
variable {f u : Field N}
open Angular Module
variable {i₀ : Fin N} {σ : Fin N →₀ ℕ}

lemma other_choose (hN : 3 ≤ N) (l : ℕ) :
    Nat.choose (N+l-1) l = (l+(N-1)).choose (N-1) := by
  rw [show N+l-1 = l+(N-1) by omega,Nat.choose_symm_add]

lemma count_low (hN : 3 ≤ N) (l : ℕ) :
    finrank ℝ (low N l) = (l+(N-1)-2).choose (N-1) := by
  match l with
  | 0 | 1 => rw [low,finrank_bot,Nat.choose_eq_zero_of_lt (by omega)]
  | l+2 =>
    rw [rank_low (by omega),other_choose hN,show l+2+(N-1)-2 = l+(N-1) by omega]

lemma offset_zero (hN : 3 ≤ N) : offset N 0 = 0 := by
  unfold offset
  dsimp only
  rw [Nat.choose_eq_zero_of_lt (by omega),Nat.choose_eq_zero_of_lt (by omega),Nat.add_zero]

lemma offset_step (hN : 3 ≤ N) (l : ℕ) : offset N (l+1) = offset N l + dim N l := by
  have h := rank_split hN l
  rw [count_low hN,other_choose hN] at h
  unfold offset
  dsimp only
  rw [show l+1+(N-1)-1 = l+(N-1) by omega,show l+1+(N-1)-2 = l+(N-1)-1 by omega]
  omega

theorem count (hN : 3 ≤ N) (l : ℕ) :
    ∑ j ∈ Finset.range l, finrank ℝ (harmonics N j) = offset N l := by
  induction l with
  | zero => simp [offset_zero hN]
  | succ l ih => rw [Finset.sum_range_succ,ih,offset_step hN]; rfl

lemma dim_pos (hN : 3 ≤ N) (l : ℕ) : 0 < dim N l := by
  let p : harmonics N l := ⟨gegen (pole N) l,solid _ _⟩
  have he : p ≠ 0 := fun h =>
    (north_pos hN (pole_mem (by omega)) l).ne' (congrFun (congrArg Subtype.val h) (pole N))
  have : Nontrivial (harmonics N l) := ⟨p,0,he⟩
  exact finrank_pos

lemma offset_strict (hN : 3 ≤ N) : StrictMono (offset N) := by
  apply strictMono_nat_of_lt_succ
  intro l
  rw [offset_step hN]
  exact Nat.lt_add_of_pos_right (dim_pos hN l)


end Corner.Homogeneous
