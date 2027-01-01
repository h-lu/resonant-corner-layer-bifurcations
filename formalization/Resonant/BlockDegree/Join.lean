module
public import Resonant.BlockDegree.Alive

@[expose] public noncomputable section
namespace Corner.BlockDegree
open Set Filter Topology Metric 
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 460000
open BallZero PacketParts
open CenterRank (single)
variable {k n m j r : ℕ} {x y : E k} {a b c h t ε K J T S : ℝ}
  {q : Fin r → ℕ} {D : ∀ l, E k →L[ℝ] E (q l)}
  {v : Normal} {M : Fin r → Cylinder} {A : Set ℝ}
  {e : Fin k → Packet r} {e₀ : ∀ l, Fin (q l) → Packet 1}
  {Φ : E k → ℝ} {F : ∀ l, E (q l) → ℝ} {l : Fin r}

def join (D : ∀ l, E k →L[ℝ] E (q l)) (z : ∀ l, E (q l)) :=
  ∑ l, (D l).adjoint (z l)

lemma inner_join (D : ∀ l, E k →L[ℝ] E (q l)) (z : ∀ l, E (q l)) (x : E k) :
    ⟪join D z,x⟫ = ∑ l, ⟪z l,D l x⟫ := by
  simp [join,sum_inner,ContinuousLinearMap.adjoint_inner_left]

variable (H : Split v M h A e e₀ D)
include H

lemma recover (x : E k) : join D (fun l => D l x) = x := by
  apply ext_inner_right ℝ
  intro y
  rw [inner_join,← H.pairing]

lemma extract (z : ∀ l, E (q l)) (l : Fin r) : D l (join D z) = z l := by
  apply ext_inner_right ℝ
  intro y
  obtain ⟨x,hx,he⟩ := H.axis l y
  have ht := H.pairing (join D z) x
  rw [inner_join, Finset.sum_eq_single l,Finset.sum_eq_single l,hx] at ht
  · exact ht.symm
  · intro i _ hi; simp [he i hi]
  · simp
  · intro i _ hi; simp [he i hi]
  simp

lemma squares (x : E k) : ‖x‖^2 = ∑ l, ‖D l x‖^2 := by
  simpa only [real_inner_self_eq_norm_sq] using H.pairing x x

lemma bound (x : E k) (l : Fin r) : ‖D l x‖ ≤ ‖x‖ := by
  have h : ‖D l x‖^2 ≤ ‖x‖^2 := by
    rw [squares H]
    exact Finset.single_le_sum (f := fun l => ‖D l x‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  exact le_of_sq_le_sq h (norm_nonneg _)

lemma large (hx : ‖x‖ = 1) : ∃ l, 1 / (r+1:ℝ) ≤ ‖D l x‖ := by
  by_contra! hh
  have hs : ‖x‖^2 ≤ ∑ _ : Fin r, 1 / (r+1:ℝ) := by
    rw [squares H]
    refine Finset.sum_le_sum (fun l _ => ?_)
    exact (pow_le_of_le_one (norm_nonneg _) ((bound H x l).trans_eq hx) (by decide : (2:ℕ) ≠ 0)).trans
      (hh l).le
  simp only [hx, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one_div] at hs
  exact (div_lt_one (by positivity : (0:ℝ) < r+1)).mpr (lt_add_one _) |>.not_ge hs

end Corner.BlockDegree
