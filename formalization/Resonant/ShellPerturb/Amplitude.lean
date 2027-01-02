module
public import Resonant.ShellPerturb.Deficit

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
open Shell ShellInvariant ShellLevels RadialGround SeedEstimate
variable {χ η f g : Line} {I : ℝ} {D : Built v (0 : Field N) R} {H : Built v (seed N k I χ) U}
  {hd : Geometry ((shell N).mean p)} {hN : 2 ≤ N}
open Angular Harmonic ShellRadial
variable {S : System N h (R h) f δ} {Y W : Field N}
variable {γ ρ τ ξ β : ℝ}


lemma before (A : Resolution B h u) (hc : Count B.d h u (Iio μ) n) :
    A.val i < μ ↔ i < n := by
  obtain ⟨_,m,j,h₁,h₂,h₃,h₄⟩ := order A i
  constructor
  · intro hi
    exact h₄.trans (count_mono (Iic_subset_Iio.mpr hi) h₂ hc)
  intro hi
  by_contra! hn
  have := count_mono (Iio_subset_Iio hn) hc h₁
  omega

lemma small_sum {f : ℕ → ℝ} (hρ : ρ ≤ 1) (hn : 2*(n:ℝ)*ρ < 1)
    (hJ : J ⊆ Finset.range n) (ht : 1/2 ≤ ∑ i ∈ J, (f i)^2) :
    ∃ i ∈ J, ρ < |f i| := by
  by_contra! he
  have hh : ∀ i ∈ J, (f i)^2 ≤ ρ := by
    intro i hi
    rw [← _root_.sq_abs,sq]
    exact (mul_le_of_le_one_right (abs_nonneg _) ((he i hi).trans hρ)).trans (he i hi)
  have hs := ht.trans (Finset.sum_le_sum hh)
  rw [Finset.sum_const,nsmul_eq_mul] at hs
  have hc : (J.card:ℝ) ≤ n := by
    exact_mod_cast (Finset.card_le_card hJ).trans_eq (Finset.card_range n)
  by_cases hp : 0 ≤ ρ
  · linarith [mul_le_mul_of_nonneg_right hc hp]
  linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) J.card) (le_of_not_ge hp)]

lemma amplitude (A : Resolution B h (F h)) (hq : Quasi B h F μ ψ s)
    (hs : Sparse B.d h (F h)) (hh : h ≤ 1)
    (hr : 0 < r) (hr' : r ≤ 1) (hm : μ+r ≤ 1) (hc : s ≤ r*(1/8)) :
    ∃ i, |A.val i-μ| ≤ r ∧ h^N < |Pairing B.d (A.fields i) ψ| := by
  let n := (A.val ⁻¹' Iic 1).ncard
  have hn := A.count (bddAbove_Iic (a := (1:ℝ)))
  let J := (Finset.range n).filter (fun i => |A.val i-μ| ≤ r)
  have hg (j) (hj : j ∉ J) : r ≤ |A.val j-μ| := by
    by_contra! ht
    apply hj
    have hb : A.val j ≤ 1 := by linarith [(abs_lt.mp ht).2]
    obtain ⟨_,_,_,_,hx,_,hz⟩ := order A j
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (hz.trans (count_mono (Iic_subset_Iic.mpr hb) hx hn)),ht.le⟩
  have ht := hq.project A hr hr' (by norm_num : (1:ℝ)/8 ≤ 1) hc hg
  obtain ⟨i,hi,hi'⟩ := small_sum (f := fun j => A.coeff j (sample B ψ))
    (pow_le_one₀ A.pos.le hh) (hs _ hn) (Finset.filter_subset _ _) ((by norm_num
      : (1:ℝ)/2 ≤ 1-2*(1/8)).trans ht)
  rw [Resolution.coeff,pair_rep (A.field_eq i) (read_sample B (classical_cont hq.field))] at hi'
  exact ⟨i,(Finset.mem_filter.mp hi).2,hi'⟩



lemma exclusive (A : Resolution B h u)
    (hp : ContinuousOn φ B.d.closed) (hm : Pairing B.d φ φ = 1)
    (hi : 1/2 < Pairing B.d (A.fields i) φ ^ 2)
    (hj : 1/2 < Pairing B.d (A.fields j) φ ^ 2) : i = j := by
  by_contra hn
  have hv (k) : A.coeff k (sample B φ) = Pairing B.d (A.fields k) φ :=
    pair_rep (A.field_eq k) (read_sample B hp)
  have hh := bessel A {i,j} (sample B φ)
  rw [Finset.sum_pair hn,hv,hv,← pair_self,pair_rep (read_sample B hp) (read_sample B hp),hm] at hh
  linarith


end Corner.ShellPerturb
