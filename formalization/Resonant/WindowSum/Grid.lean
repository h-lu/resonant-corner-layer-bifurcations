module
public import Resonant.WindowSum.Scheme

@[expose] public noncomputable section
namespace Corner.WindowSum
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {Y : Cylinder} {L : Levels} {ψ : Traveling}
    {N k n m j i M : ℕ} {a b c r s t C A B H p θ ε δ ρ η h x y D : ℝ}
    {d : Data N} {U : Family N} {f : Field N} {σ : Bool}
open Centers MeanWindow SingularPatch
open scoped ENNReal
open WindowGap
variable {ι X : Type} {I : Set ℝ} {V : ι → Set ℝ} {R : ℝ} {z : ℕ → ℕ → ℝ}

variable {S : Scheme v Y L p}

def segment (a : ℝ) (n : ℕ) := Ico (a*n) (a*(n+1))
def floorIndex (a x : ℝ) := ⌊x/a⌋₊

lemma lies (ha : 0 < a) (hx : 0 ≤ x) : x ∈ segment a (floorIndex a x) :=
  ⟨(le_div_iff₀' ha).mp (Nat.floor_le (div_nonneg hx ha.le)),
    (div_lt_iff₀' ha).mp (Nat.lt_floor_add_one _)⟩

lemma length : volume (segment a n) = ENNReal.ofReal a := by
  rw [segment,Real.volume_Ico,show a * ((n:ℝ)+1) - a*n = a by ring]

variable (Y : Cylinder)

def linear (R : ℝ) (u : Key) := segment (R*Y.ρ) u.1
def planar (R : ℝ) (u : Key) := segment (R*Y.ρ) u.1 ×ˢ segment R u.2

def factor := (ENNReal.ofReal Y.ρ)⁻¹

lemma size_linear (hρ : 0 < Y.ρ) (hR : 0 < R) (u : Key) :
    factor Y * volume (linear Y R u) = ENNReal.ofReal (R^(2-1 : ℕ)) := by
  rw [linear,length,ENNReal.ofReal_mul hR.le,mul_comm (ENNReal.ofReal R),factor,
    ← mul_assoc,ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hρ).ne' ENNReal.ofReal_ne_top,one_mul]
  norm_num

lemma size_planar (hρ : 0 < Y.ρ) (hR : 0 < R) (u : Key) :
    factor Y * volume (planar Y R u) = ENNReal.ofReal (R^(3-1 : ℕ)) := by
  rw [planar,Measure.volume_eq_prod,Measure.prod_prod,← mul_assoc,← linear,size_linear Y hρ hR,
    length,← ENNReal.ofReal_mul (by positivity)]
  norm_num [sq]

structure Grid (X : Type) [MeasureSpace X] (Y : Cylinder) (N : ℕ) where
  tile : ℝ → Key → Set X
  measurable : ∀ R u, MeasurableSet (tile R u)
  size : ∀ R > 0, ∀ u, factor Y * volume (tile R u) ≤ ENNReal.ofReal (R^(N-1))

def row (hρ : 0 < Y.ρ) : Grid ℝ Y 2 :=
  ⟨linear Y,fun _ _ => measurableSet_Ico,fun _ h u => (size_linear Y hρ h u).le⟩

def rows (hρ : 0 < Y.ρ) : Grid (ℝ × ℝ) Y 3 :=
  ⟨planar Y,fun _ _ => measurableSet_Ico.prod measurableSet_Ico,
    fun _ h u => (size_planar Y hρ h u).le⟩

end Corner.WindowSum
