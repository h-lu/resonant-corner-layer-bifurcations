module
public import Resonant.PoleCount.Grid

@[expose] public noncomputable section
namespace Corner.PoleCount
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
variable {E : ℕ → ℕ → Set ℝ} {F : Set ℝ}

lemma union (E : ℕ → ℕ → Set ℝ) (q m : ℕ) :
    volume (⋃ z, thin q m E z) ≤ ENNReal.ofReal (InverseSquare.cost (q^4) m) := by
  refine (measure_iUnion_fintype_le volume _).trans
    ((Finset.sum_le_sum (fun z _ => thin_bound E z)).trans ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
    nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply le_of_eq
  congr 1
  unfold density cost InverseSquare.cost
  push_cast
  field_simp

def Neighbors (E : ℕ → ℕ → Set ℝ) (x : ℝ) :=
  ∀ q : ℕ, x ∈ Ico (0:ℝ) q → ∀ᶠ m in atTop, ∀ n, n < q*(m+1) → x ∈ E m n →
    ∃ y ∈ E m n, |y-x| ≤ width q m ∧ cost q m < |y-x|

lemma neighbors (E : ℕ → ℕ → Set ℝ) : ∀ᵐ x ∂volume, Neighbors E x := by
  have hh : ∀ᵐ x ∂volume, ∀ q, ∀ᶠ m in atTop, x ∉ ⋃ z, thin q m E z :=
    ae_all_iff.mpr fun q => InverseSquare.avoid (q := q^4) (union E q)
  filter_upwards [hh] with x hx q hq
  filter_upwards [hx q] with m hm n hn he
  by_contra! h
  exact hm (mem_iUnion.mpr ⟨(⟨n,hn⟩,⟨bin q m x,index hq m⟩),he,hq,rfl,h⟩)

lemma width_scale (hq : 0 < q) (ha : 0 < a) (hh : 0 < h) (hm : a/8 ≤ (h*m)^2) :
    width q m ≤ (Real.sqrt (a/8))⁻¹ ^ 5 * h^5 := by
  have he := Real.sqrt_le_iff.mpr ⟨show 0 ≤ h*m by positivity,hm⟩
  have hi : (1:ℝ) ≤ q := by exact_mod_cast hq
  rw [width,density,Nat.cast_mul,Nat.cast_pow,← mul_pow]
  refine (inv_anti₀ (by positivity) (le_mul_of_one_le_left
    (show 0 ≤ (↑(m+1):ℝ)^5 by positivity) hi)).trans ?_
  rw [← inv_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [← div_eq_inv_mul,le_div_iff₀ (by positivity),inv_mul_le_iff₀ (by positivity)]
  exact he.trans (by push_cast; nlinarith)

lemma cost_scale (hh : 0 < h) (hm : h*↑(m+1) ≤ B) (hq : 0 < q) :
    h^8 ≤ B^8 * cost q m := by
  have hi : (1:ℝ) ≤ q := by exact_mod_cast hq
  rw [cost,← mul_div_assoc,le_div_iff₀ (by positivity),← mul_pow]
  exact (pow_le_pow_left₀ (by positivity) hm _).trans (le_mul_of_one_le_right (by positivity) hi)

end Corner.PoleCount
