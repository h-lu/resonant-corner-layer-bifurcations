module
public import Resonant.PoleGap.Fourth

@[expose] public noncomputable section
namespace Corner.PoleGap
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Crossing Centers
open InverseSquare (Roots Expanding inverse)
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g : Line} {a b x y z h c r s t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
  {K : Set ℝ} {U : ℝ → Levels} {σ τ : Bool} {l k d q : ℕ}
  {H : InverseSquare.Family} {S : Meridian.Scale}

lemma distance (ht : v.a/8 ≤ (h*m)^2) (h₁ : |energy v M n m h| ≤ v.a/64)
    (h₂ : |energy v M i (degree τ m) h| ≤ v.a/64) :
    v.a/16 ≤ (h*M.ρ)^2 * |(n:ℝ)^2-(i:ℝ)^2| := by
  rw [energy_eq,meridianK,abs_le,mul_pow (h*M.ρ)] at h₁ h₂
  rw [← abs_of_nonneg (sq_nonneg (h*M.ρ)),← abs_mul]
  cases τ
  · simp only [degree,Bool.false_eq_true,↓reduceIte,Nat.cast_zero,mul_zero] at h₂
    exact le_trans (by linarith only [h₁,h₂,ht]) (neg_le_abs _)
  simp only [degree,↓reduceIte,Nat.cast_mul,Nat.cast_ofNat] at h₂
  exact le_trans (by linarith only [h₁,h₂,ht]) (le_abs_self _)


lemma choose (ha : 0 < a) (c C A B ρ : ℝ) :
    ∃ q : ℕ, B < q * Real.sqrt (a/8) ∧ 2*A*B^2 ≤ q ∧
      threshold c a C * (B^2*ρ^2) ≤ q * (a/16) := by
  obtain ⟨q,hq⟩ := exists_nat_gt (max (B / Real.sqrt (a/8)) (max (2*A*B^2)
    (threshold c a C * (B^2*ρ^2) / (a/16))))
  rw [max_lt_iff,max_lt_iff] at hq
  exact ⟨q,(div_lt_iff₀ (by positivity)).mp hq.1,hq.2.1.le,
    ((div_lt_iff₀ (by positivity)).mp hq.2.2).le⟩

lemma index (hh : 0 < h) (ht : a/8 ≤ (h*m)^2)
    (hu : h*n ≤ B) (hq : B < q * Real.sqrt (a/8)) : n < q*(m+1) := by
  have he := Real.sqrt_le_iff.mpr ⟨show 0 ≤ h*m by positivity,ht⟩
  have hb := (hu.trans_lt hq).trans_le (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg q))
  rw [mul_left_comm] at hb
  have hf : n < q*m := by exact_mod_cast (lt_of_mul_lt_mul_left hb hh.le)
  exact hf.trans_le (Nat.mul_le_mul_left _ (Nat.le_succ _))

lemma upper (hh : 0 < h) (hb : h*↑(n+m+1) ≤ B) : h*↑(m+1) ≤ B :=
  le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) hh.le) hb

lemma window (hh : 0 < h) (hA : 0 < A) (hb : h*↑(m+1) ≤ B)
    (hq : 2*A*B^2 ≤ q) : A*h^2+A*h^2 ≤ weight q m := by
  rw [weight,le_div_iff₀ (by positivity),← two_mul,← mul_assoc, mul_assoc (2*A),← mul_pow]
  exact le_trans (by gcongr) hq

lemma size (ha : 0 < a) (hc : 0 < c) (hC : 0 < C) (hh : 0 < h) (hρ : 0 < ρ)
    (hb : h*↑(m+1) ≤ B)
    (hq : threshold c a C * (B^2*ρ^2) ≤ q * (a/16))
    (hd : a/16 ≤ (h*ρ)^2 * |(n:ℝ)^2-(i:ℝ)^2|) :
    threshold c a C ≤ weight q m * |(n:ℝ)^2-(i:ℝ)^2| := by
  have hp : 0 < threshold c a C := by unfold threshold; positivity
  have he := hq.trans (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _))
  have hf := le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hb 2) (sq_nonneg ρ)) hp.le) he
  rw [weight,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < (h*ρ)^2 by positivity)
  linarith only [hf]

lemma many (ha : 0 < a) (k : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ m : ℕ, a/8 ≤ (h*m)^2 → k ≤ m := by
  have he : Tendsto (fun h : ℝ => h*k) (𝓝[>] 0) (𝓝 0) := by
    simpa using Azimuth.small.mul_const (k:ℝ)
  filter_upwards [eventually_mem_nhdsWithin,he.eventually
    (gt_mem_nhds (show 0 < Real.sqrt (a/8) by positivity))] with h hh ht m hm
  change 0 < h at hh
  have hg := lt_of_lt_of_le ht (Real.sqrt_le_iff.mpr ⟨show 0 ≤ h*m by positivity,hm⟩)
  exact_mod_cast (lt_of_mul_lt_mul_left hg hh.le).le

lemma eventual_weight (q : ℕ) : ∀ᶠ m in atTop, weight q m ∈ Icc (0:ℝ) 1 := by
  filter_upwards [eventually_ge_atTop q] with m hm
  refine ⟨weight_nn _ _,?_⟩
  rw [weight,div_le_one (by positivity)]
  exact (Nat.cast_le.mpr (show q ≤ m+1 by omega)).trans
    (le_self_pow₀ (by exact_mod_cast Nat.succ_pos m) (by decide))

end Corner.PoleGap
