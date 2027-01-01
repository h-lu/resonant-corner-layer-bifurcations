module
public import Resonant.SeedEstimate.Global

@[expose] public noncomputable section
namespace Corner.SeedEstimate
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {N n m k l i j : ℕ} {v : Normal} {R U : Family N} {a b c s r t h I : ℝ}
  {x y : E N} {f g u w χ : Line} {p q z : Field N} {O K : Set (E N)}
  {Y Z : E N → Line} {F G T : Family N} {L : ℕ → Line} {W : Coeff N}
open Shell ShellInvariant
open SeedSeries Velocity
variable {D : Built v (0 : Field N) R} {B : Built v (seed N k I χ) U}
  {H : Built v p U}

def leading (k : ℕ) (f : Line) (h : ℝ) (x : E N) :=
  h^(k+1) * quadrupole x * f (fast h x)

lemma sampled (hf : Front O (k+1-i) Y f) (hk : IsCompact K) (hs : K ⊆ O) (hi : i ≤ k+1) :
    Rate K (k+2) (sample i Y - leading k (mon (k+1-i) f)) := by
  have ht := (sample_rate hf.higher hk hs i).weaken
    (show k+2 ≤ i+(k+1-i+1) by omega)
  rw [sample_sub] at ht
  refine ht.congr ?_
  filter_upwards [self_mem_nhdsWithin] with h hh x _
  have he : h^i * h^(k+1-i) = h^(k+1) := by rw [← pow_add,Nat.add_sub_of_le hi]
  simp only [Pi.sub_apply,sample,leading,SeedSeries.head,tensor,term_val,
    Pi.smul_apply,smul_eq_mul,mon,← scale hh x,mul_pow]
  rw [← he]
  ring

lemma leading_sum (L : ℕ → Line) (k : ℕ) :
    (∑ i ∈ Finset.range (k+1+1), leading (N := N) k (mon (k+1-i) (L i))) =
      leading k (diagonal k L) := by
  ext h x
  simp only [leading,SeedSeries.diagonal,partialLine,Finset.sum_apply,Finset.mul_sum]

lemma front_local (hN : 3 ≤ N) (hv : Calibrated v) (hk : SeedOK v N k I χ)
    (hs : Setup B D O) (ha : a ≤ 1/5) (ht : slab N a ⊆ O)
    (hu : ContDiff ℝ ∞ u) (hg : PolynomialGrowth u) (he : ∀ s, A v.lower u s = s^k) :
    Rate (slab N a) (k+2) (change U R (seed N k I χ) - leading k (ShellMoment.leading I u)) := by
  obtain ⟨L,hL,hf⟩ := hs.sequence hN hv hk
  have hh : Rate (slab N a) (k+2)
      (finiteSum (delta B D) (k+1) - leading k (diagonal k L)) := by
    rw [finiteSum,← leading_sum,← Finset.sum_sub_distrib]
    exact Rate.sum fun i hi => sampled (hf i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
      (compact (by omega) a) ht (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  have heq : leading (N := N) k (ShellMoment.leading I u) = (2:ℝ) • leading k (diagonal k L) := by
    ext h x
    simp only [leading,ShellMoment.leading,Pi.smul_apply,smul_eq_mul,hL.identify hv hu hg he]
    ring
  rw [heq]
  have h₁ := hh.const_mul 2
  rw [smul_sub] at h₁
  exact (difference (by omega) hk B D ha (k+1)).trans h₁

lemma leading_bound (hN : 2 ≤ N) (hf : Continuous f) (hg : PolynomialGrowth f) (k : ℕ) :
    Rate (shell N).closed (k+1) (leading k f) := by
  obtain ⟨c,hc,hb⟩ := bounded_quad hN
  refine ⟨_,(Major.const hc.le).mul (Major.abs hf hg),?_⟩
  filter_upwards [self_mem_nhdsWithin] with h hh x hx
  change 0 < h at hh
  rw [leading,abs_mul,abs_mul,abs_of_pos (pow_pos hh _),mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (hb _ hx) (abs_nonneg _)) (pow_nonneg hh.le _)

theorem front (hN : 3 ≤ N) (hv : Calibrated v) (hk : SeedOK v N k I χ)
    (B : Built v (seed N k I χ) U) (D : Built v (0 : Field N) R)
    (hu : ContDiff ℝ ∞ u) (hg : PolynomialGrowth u) (he : ∀ s, A v.lower u s = s^k) :
    Rate (shell N).closed (k+2)
      (change U R (seed N k I χ) - leading k (ShellMoment.leading I u)) := by
  obtain ⟨a,ha,ha',hs⟩ := setup hk.2.2.2 B D
  have ht := front_local hN hv hk hs ((half_lt_self ha).le.trans ha') (small_slab ha) hu hg he
  have hf := leading_bound (N := N) (f := ShellMoment.leading I u) (by omega)
    (continuous_const.mul hu.continuous) (hg.constant_mul _) k
  exact ht.extend ((basic (by omega) hv hk B D).sub (hf.weaken (Nat.zero_le _))) (half_pos ha)

end Corner.SeedEstimate
