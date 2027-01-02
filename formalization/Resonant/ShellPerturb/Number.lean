module
public import Resonant.ShellPerturb.Trace

@[expose] public noncomputable section
namespace Corner.ShellPerturb
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
open Physical Nonlinear Folds Reduce Locality
variable {N i j k l n m : ℕ} {d e : Data N} {B B' : Base N} {v : Normal}
  {a b c r s t ε δ μ h C M : ℝ} {φ ψ u w p q z : Field N} {F G R U : Family N}
  {x y : E N} {J : Finset ℕ}


def Sparse (d : Data N) (h : ℝ) (u : Field N) :=
  ∀ n, Count d h u (Iic 1) n → 2*(n:ℝ)*h^N < 1

lemma sparse {O : Set (E N)} (hN : 1 ≤ N) (hd : Geometry d) (hu : Reference v d O U) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), Sparse d h (U h) := by
  obtain ⟨C,hC,ht⟩ := Counting.population hd hu.1 hu.2.2.1
  filter_upwards [ht,NormalGap.tiny_mul (by norm_num : (0:ℝ)<1/2) (2*C),
    self_mem_nhdsWithin] with h ht hh hp n hn
  change 0 < h at hp
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (ht n hn) (by norm_num : 0 ≤ (2:ℝ))) (by positivity : 0 ≤ h^N)) ?_
  rw [← mul_assoc,mul_assoc (2*C),← Real.rpow_natCast h N,← Real.rpow_add hp,
    Nat.cast_sub hN,Nat.cast_one,show -((N:ℝ)-1)+N = 1 by ring,Real.rpow_one]
  linarith

lemma Sparse.index (hs : Sparse B.d h u) (A : Resolution B h u) (hi : A.val i ≤ 1) :
    2*((i:ℝ)+1)*h^N < 1 := by
  obtain ⟨_,m,n,_,hc,_,hn⟩ := order A i
  have hcount := A.count (bddAbove_Iic (a := (1:ℝ)))
  have hle : (i:ℝ)+1 ≤ ((A.val ⁻¹' Iic 1).ncard:ℝ) := by
    exact_mod_cast hn.trans (count_mono (Iic_subset_Iic.mpr hi) hc hcount)
  have := A.pos
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle
    (by norm_num : 0 ≤ (2:ℝ))) (by positivity)) (hs _ hcount)

lemma small_error (C : ℝ) (hk : N+3 ≤ k) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), C*h^(k+1) ≤ h^3*h^N := by
  filter_upwards [RefBuild.small,NormalGap.tiny_mul zero_lt_one C] with h he hh
  rw [pow_succ,← pow_add,← mul_assoc,show C*h^k*h = h*C*h^k by ring]
  exact (mul_le_of_le_one_left (pow_nonneg he.1.le _) hh).trans
    (pow_le_pow_of_le_one he.1.le he.2.le (by omega))

lemma one_sided (A : Resolution B h (F h)) (A' : Resolution B' h (G h))
    (he : B.d.Ω = B'.d.Ω) (hs : Sparse B.d h (F h))
    (hp : ∀ b φ, Mode B.d h (F h) b φ → b ≤ 1 → Quasi B' h G b φ s)
    (hh : h ≤ 1) (hc : s ≤ h^3*h^N) (hi : A.val i ≤ 1) :
    A'.val i ≤ A.val i + h^3 :=
  compare A A' he hp (pow_pos A.pos _) (pow_le_one₀ A.pos.le hh)
    (pow_le_one₀ A.pos.le hh) hc hi (hs.index A hi)


end Corner.ShellPerturb
