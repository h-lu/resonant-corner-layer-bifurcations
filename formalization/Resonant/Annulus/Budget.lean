module
public import Resonant.Annulus.Diagonal
public import Resonant.Annulus.Series
@[expose] public noncomputable section
namespace Corner.Annulus
open Set Filter Topology Metric
open scoped ContDiff Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 400000
variable {N : ℕ} {d : Data N} {D : Set (E N)} {x y : E N}
  {v : Normal} {p : Pulses N} {U V : Family N} {g f φ ψ : Field N} {χ χ₁ χ₂ : Line}
  {i j n k J : ℕ} {a b c ρ r s t h C L γ ε K P : ℝ}
  {H : ℕ → ℝ} {Y : Set (Field N)} {u w : Controls}

lemma nu_eq (p : Pulses N) (hh : 0 < p.H i) : p.nu i = p.H i ^ (p.J+i+N) := by
  rw [Pulses.nu,Pulses.S,← Real.rpow_add hh,add_neg_cancel_right,Real.rpow_natCast]

lemma factors (p : Pulses N) (hh : p.H i ∈ Ioc 0 1) (hl : 0 < p.L) (hn : n ≤ p.J+i) :
    p.H i * p.S i ∈ Icc 0 (p.H i ^ n) ∧ p.H i * p.nu i ∈ Icc 0 (p.H i ^ n) := by
  have hp := hh.1
  have hz : 0 < p.S i := Real.rpow_pos_of_pos hp _
  have hD : 0 < p.D₀ := by unfold Pulses.D₀; positivity
  have hr : p.nu i ≤ p.H i ^ n := by
    rw [nu_eq _ hp]
    exact pow_le_pow_of_le_one hp.le hh.2 (hn.trans (Nat.le_add_right ..))
  have hs : p.S i ≤ p.nu i := by
    rw [nu_eq _ hp,Pulses.S,← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hp hh.2 (le_add_of_nonneg_right hD.le)
  exact ⟨⟨(mul_pos hp hz).le,(mul_le_of_le_one_left hz.le hh.2).trans (hs.trans hr)⟩,
    ⟨(mul_pos hp (hz.trans_le hs)).le,(mul_le_of_le_one_left (hz.le.trans hs) hh.2).trans hr⟩⟩

lemma scaled_peak (hf : ContDiff ℝ ∞ f) (ha : a ∈ Icc 0 (h^n))
    (he : ∀ x, h^n * ‖iteratedFDeriv ℝ k f x‖ ≤ h) :
    peak k (a • f) ≤ h := by
  apply peak_le
  intro x
  rw [iteratedFDeriv_const_smul_apply (hf.contDiffAt.of_le (by simp)),norm_smul,
    Real.norm_of_nonneg ha.1]
  exact (mul_le_mul_of_nonneg_right ha.2 (norm_nonneg _)).trans (he x)

structure Budget (p : Pulses N) (n : ℕ) (ε : ℝ) : Prop where
  reg : ∀ i, TestField (p.e i) ∧ TestField (p.f i)
  early : ∀ k ≤ n, ∀ i, weight p k i ≤ ε/4 * unit i
  late : ∀ k, ∀ᶠ i in atTop, weight p k i ≤ ε/4 * unit i ∧
    ∀ j < i, weight p k i ≤ p.H j^(3*(p.J+j)) * unit i

namespace Budget
variable (q : Budget p n ε)
include q

lemma pos (k i : ℕ) : 0 ≤ weight p k i :=
  add_nonneg (peak_pos ((q.reg i).1.smul _) _) (peak_pos ((q.reg i).2.smul _) _)

lemma terms : Terms p := by
  refine ⟨fun i => (q.reg i).1.smul _,fun i => (q.reg i).2.smul _,fun k => ?_⟩
  refine Summable.of_norm_bounded_eventually_nat (geom.mul_left (ε/4)) ?_
  filter_upwards [q.late k] with i hi
  rw [Real.norm_of_nonneg (q.pos k i)]
  exact hi.1

lemma small (he : 0 < ε) (hk : k ≤ n) : (∑' i, weight p k i) < ε := by
  apply ((q.terms.bound k).tsum_le_tsum (q.early k hk) (geom.mul_left (ε/4))).trans_lt
  rw [tsum_mul_left,total_unit]
  linarith

lemma fast (hh : Down p.H) (k : ℕ) :
    ∀ᶠ i in atTop, rest p k (i+1) ≤ 2 * p.H i^(3*(p.J+i)) := by
  obtain ⟨j,hj⟩ := eventually_atTop.mp (q.late k)
  filter_upwards [eventually_ge_atTop j] with i hi
  have hc := geom.mul_left (p.H i^(3*(p.J+i)))
  have he (m : ℕ) : weight p k (m+(i+1)) ≤ p.H i^(3*(p.J+i)) * unit m := by
    refine ((hj _ (by omega : j ≤ m+(i+1))).2 i (by omega)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (hh.1 i).le _)
    exact pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (Nat.le_add_right ..)
  apply (((summable_nat_add_iff (i+1)).mpr (q.terms.bound k)).tsum_le_tsum he hc).trans_eq
  rw [tsum_mul_left,total_unit,mul_comm]

end Budget

end Corner.Annulus
