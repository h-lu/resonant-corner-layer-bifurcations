module
public import Resonant.PoleGap.Block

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

def density (q m : ℕ) := q*(m+1)^5
def width (q m : ℕ) : ℝ := (density q m : ℝ)⁻¹
def cost (q m : ℕ) : ℝ := (q:ℝ)/(↑(m+1):ℝ)^8

def bin (q m : ℕ) (x : ℝ) := ⌊(density q m : ℝ)*x⌋₊
def Isolated (F : Set ℝ) (q m : ℕ) (x : ℝ) :=
  ∀ y ∈ F, |y-x| ≤ width q m → |y-x| ≤ cost q m

abbrev Grid (q m : ℕ) := Fin (q*(m+1)) × Fin (density q m*q)
def thin (q m : ℕ) (E : ℕ → ℕ → Set ℝ) (z : Grid q m) :=
  {x ∈ E m z.1 | x ∈ Ico (0:ℝ) q ∧ bin q m x = z.2 ∧ Isolated (E m z.1) q m x}

lemma positive (hq : 0 < q) (m : ℕ) : 0 < (density q m:ℝ) := by
  unfold density
  positivity

lemma index (hx : x ∈ Ico (0:ℝ) q) (m : ℕ) : bin q m x < density q m*q := by
  have hp := positive (show 0 < q by exact_mod_cast hx.1.trans_lt hx.2) m
  unfold bin
  have he := (Nat.floor_le (mul_nonneg hp.le hx.1)).trans_lt
    (mul_lt_mul_of_pos_left hx.2 hp)
  exact_mod_cast he

lemma same (hx : x ∈ Ico (0:ℝ) q) (hy : y ∈ Ico (0:ℝ) q)
    (he : bin q m x = bin q m y) : |y-x| ≤ width q m := by
  have hp := positive (show 0 < q by exact_mod_cast hx.1.trans_lt hx.2) m
  have hh (r : ℝ) (hr : 0 ≤ r) :
      (bin q m r:ℝ) ≤ density q m * r ∧ density q m * r < (bin q m r:ℝ) + 1 :=
    ⟨Nat.floor_le (by positivity),Nat.lt_floor_add_one _⟩
  have hu := hh x hx.1
  rw [he] at hu
  rw [width,← one_div,le_div_iff₀ hp,← abs_of_pos hp,← abs_mul,abs_le]
  constructor <;> linarith only [hu,hh y hy.1]

lemma thin_bound (E : ℕ → ℕ → Set ℝ) (z : Grid q m) :
    volume (thin q m E z) ≤ ENNReal.ofReal (4*cost q m) := by
  rcases (thin q m E z).eq_empty_or_nonempty with he|⟨x,hx⟩
  · simp [he]
  have ht : thin q m E z ⊆ Icc (x-cost q m) (x+cost q m) := by
    intro y hy
    have hs := hx.2.2.2 y hy.1 (same hx.2.1 hy.2.1 (hx.2.2.1.trans hy.2.2.1.symm))
    rw [abs_le] at hs
    constructor <;> linarith only [hs]
  refine (measure_mono ht).trans ?_
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_le_ofReal (by linarith [show 0 ≤ cost q m by unfold cost; positivity])

end Corner.PoleCount
