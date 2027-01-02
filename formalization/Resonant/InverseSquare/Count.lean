module
public import Resonant.InverseSquare.Width
public import Mathlib.Analysis.PSeries
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

@[expose] public noncomputable section
namespace Corner.InverseSquare
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Crossing
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {F : Bool → Line} {f g : Line} {a b x y h c r s t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
open Centers Azimuth
variable {K : Set ℝ} {U : ℝ → Levels} {σ τ : Bool} {l k d q : ℕ}
variable {H : Family}


abbrev Quad (k : ℕ) := Fin (k+1) × Fin (k+1) × Fin (k+1) × Fin (k+1)

def window (q k : ℕ) : ℝ := (q:ℝ) / (↑(k+1) : ℝ)^6

def close (K : Set ℝ) (H : Family) (j d q : ℕ) (σ τ : Bool) (k : ℕ) (z : Quad k) :=
  let n := z.1.val
  let m := z.2.1.val
  let i := z.2.2.1.val
  let l := z.2.2.2.val
  if j ≤ n+m ∧ j ≤ i+l ∧ d ≤ n ∧ i < n then
    {x ∈ K | |inverse (H n m σ) x - inverse (H i l τ) x| ≤ window q k}
  else ∅

def cost (q k : ℕ) : ℝ := 4 * q * (1 / (↑(k+1) : ℝ)^2)

lemma card (k : ℕ) : Fintype.card (Quad k) = (k+1)^4 := by
  simp only [Quad,Fintype.card_prod,Fintype.card_fin]
  ring

lemma union_bound {s : Quad k → Set ℝ} (hs : ∀ z, volume (s z) ≤ ENNReal.ofReal (4*window q k)) :
    volume (⋃ z, s z) ≤ ENNReal.ofReal (cost q k) := by
  refine (measure_iUnion_fintype_le volume s).trans
    ((Finset.sum_le_sum (fun z _ => hs z)).trans ?_)
  rw [Finset.sum_const,Finset.card_univ,card,nsmul_eq_mul,
    ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply le_of_eq
  congr 1
  rw [window,cost,Nat.cast_pow]
  have hh : 0 < (↑(k+1):ℝ) := by positivity
  field_simp

lemma cost_sum (q : ℕ) : Summable (cost q) :=
  ((summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))).mul_left (4*(q:ℝ))

lemma avoid {s : ℕ → Set ℝ} (hs : ∀ k, volume (s k) ≤ ENNReal.ofReal (cost q k)) :
    ∀ᵐ x ∂volume, ∀ᶠ k in atTop, x ∉ s k := by
  apply ae_eventually_notMem
  refine ne_top_of_le_ne_top ?_ (tsum_le_tsum (f := fun k => volume (s k)) (g := fun k => ENNReal.ofReal (cost q k)) hs)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by unfold cost; positivity) (cost_sum q)]
  exact ENNReal.ofReal_ne_top


end Corner.InverseSquare
