module
public import Resonant.Polarization.Inclusion

@[expose] public noncomputable section
namespace Corner.Polarization
open Set Filter Topology Equiv
open scoped Classical ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 420000
variable {j k n N : ℕ} {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {f : B → ℝ} {x : B} {A : B [×n]→L[ℝ] ℝ} {c ε : ℝ}

theorem from_ball (hc : 0 ≤ c) (hb : ∀ z : Fin n → B, (∀ i, ‖z i‖ ≤ 1) → |A z| ≤ c) :
    ‖A‖ ≤ c := by
  apply ContinuousMultilinearMap.opNorm_le_bound hc
  intro z
  let y := fun i => ‖z i‖⁻¹ • z i
  have hy (i) : ‖y i‖ ≤ 1 := by
    by_cases hz : z i = 0
    · simp [y,hz]
    exact (norm_smul_inv_norm hz).le
  have he : z = fun i => ‖z i‖ • y i := by
    funext i
    by_cases hz : z i = 0
    · simp [y,hz]
    exact (smul_inv_smul₀ (norm_ne_zero_iff.mpr hz) _).symm
  calc
    _ = ‖A (fun i => ‖z i‖ • y i)‖ := congrArg (fun u => ‖A u‖) he
    _ = |A y| * ∏ i, ‖z i‖ := by
      rw [A.map_smul_univ (fun i => ‖z i‖) y,smul_eq_mul,Real.norm_eq_abs,abs_mul,
        abs_of_nonneg (Finset.prod_nonneg (fun i _ => norm_nonneg (z i))),mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hb y hy) (by positivity)

lemma scaled (hn : n ≤ 4) (h : ∀ x : B, ‖x‖ ≤ 1 → |A (fun _ => x)| ≤ ε)
    (x : B) (hx : ‖x‖ ≤ 4) : |A (fun _ => x)| ≤ 256 * ε := by
  have hs : ‖(4:ℝ)⁻¹ • x‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]
    linarith
  have he := A.map_smul_univ (fun _ => (4:ℝ)) (fun _ => (4:ℝ)⁻¹ • x)
  simp only [smul_inv_smul₀ (show (4:ℝ) ≠ 0 by norm_num),Finset.prod_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul] at he
  rw [he,abs_mul,abs_of_nonneg (show 0 ≤ (4:ℝ)^n by positivity)]
  have ht : (4:ℝ)^n ≤ 256 := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hn).trans (by norm_num)
  exact mul_le_mul ht (h _ hs) (abs_nonneg _) (by norm_num)

open Finset

theorem bound (hn : n ≤ 4) (hA : Invariant A) (hε : 0 ≤ ε)
    (h : ∀ x : B, ‖x‖ ≤ 1 → |A (fun _ => x)| ≤ ε) : ‖A‖ ≤ 4096 * ε := by
  apply from_ball (by positivity)
  intro z hz
  have ht := formula A z
  simp_rw [hA z] at ht
  rw [sum_const,card_univ,nsmul_eq_mul] at ht
  have hm (s : Finset (Fin n)) : ‖∑ i ∈ univ \ s, z i‖ ≤ 4 := by
    refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ (fun i _ => hz i)).trans ?_)
    rw [nsmul_eq_mul,mul_one]
    exact_mod_cast (card_le_univ (univ \ s)).trans (by simpa using hn)
  have hd : 1 ≤ (Fintype.card (Perm (Fin n)) : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr (inferInstance : Nonempty (Perm (Fin n)))
  calc
    _ ≤ _ := le_mul_of_one_le_left (abs_nonneg (A z)) hd
    _ = |(Fintype.card (Perm (Fin n)) : ℝ) * A z| := by rw [abs_mul,abs_of_nonneg (zero_le_one.trans hd)]
    _ ≤ _ := by
      rw [← ht]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      refine (sum_le_card_nsmul _ _ (256*ε) (fun s _ => ?_)).trans ?_
      · rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
        exact scaled hn h _ (hm s)
      · rw [card_powerset,card_univ,Fintype.card_fin,nsmul_eq_mul]
        have ht' : ((2^n : ℕ):ℝ) ≤ 16 := by
          push_cast
          exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn).trans (by norm_num)
        nlinarith [mul_le_mul_of_nonneg_right ht' hε]

end Corner.Polarization
