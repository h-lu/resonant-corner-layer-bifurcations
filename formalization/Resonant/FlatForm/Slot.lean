module
public import Resonant.Trial.Reduction

@[expose] public noncomputable section
namespace Corner.FlatForm
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Meridian
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g w : Wave} {a b x y h c r t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
variable {S : Scale} {P : Strip.Bound S M h} {u : Wave} {l k : ℕ}
open Centers Quartic
variable {σ τ : Bool}
variable {p q : ℝ} {s : ℂ}
variable {e d ξ ζ : Wave} {α β γ μ : ℂ}
variable {R : ℝ} {z : ℝ}
open Strip Trial
variable {F G : Strip.Field} {I J₀ : Axis} {p₀ : Plane}


def wt (h : ℝ) : Row := ![1,1,h]

lemma wt_nonneg (hh : 0 ≤ h) (i : Axis) : 0 ≤ wt h i := by
  fin_cases i
  · exact zero_le_one
  · exact zero_le_one
  · exact hh

lemma slot_size (hh : 0 ≤ h) (i : Axis) (f : Wave) :
    wt h i * waveNorm (atSlot (waveJet f) i) ≤ Trial.size h f := by
  fin_cases i
  · exact (one_mul _).trans_le (le_size hh f)
  · change 1 * waveNorm (dz f) ≤ _
    rw [one_mul]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (wave_nonneg _))
      (mul_nonneg hh (wave_nonneg _))
  exact le_add_of_nonneg_left (add_nonneg (wave_nonneg _) (wave_nonneg _))

lemma mult_bound (hF : Good F) (hb : ∀ p, |F p| ≤ c) (y : H) :
    ‖mult F y‖ ≤ c * ‖y‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hF.mult_ae y] with p hp
  rw [hp,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)

lemma pair_bound {y d : H} (hF : Good F) (hb : ∀ p, |F p| ≤ c) (hf : Rep y f) (hg : Rep d g) :
    ‖⟪y,mult F d⟫_ℂ‖ ≤ period * c * waveNorm f * waveNorm g := by
  have hp := Meridian.positive
  refine ((norm_inner_le_norm ..).trans
    (mul_le_mul_of_nonneg_left (mult_bound hF hb _) (norm_nonneg _))).trans_eq ?_
  rw [hf.normalized,hg.normalized]
  have hs := Real.sqrt_pos.mpr hp
  field_simp
  rw [Real.sq_sqrt hp.le]

def Control (S : Scale) (M : Cylinder) (h c : ℝ) :=
  0 ≤ c ∧ ∀ i j p, |Strip.correction S M h i j p| ≤ c * wt h i * wt h j



lemma Control.entry_le (hd : Valid M h) (hc : Control S M h c)
    (hf : rapidWave f) (hg : rapidWave g) (i j : Axis) :
    ‖⟪Meridian.lift S hf,entry S (Strip.correction S M h i j) i j (Meridian.lift S hg)⟫_ℂ‖ ≤
      period * c * Trial.size h f * Trial.size h g := by
  rw [entry_pair]
  refine (pair_bound (hd.corrected S i j).good (hc.2 i j)
    (slot_rep (lifted S hf) i) (slot_rep (lifted S hg) j)).trans ?_
  have ht := mul_le_mul (slot_size hd.hp.le i f) (slot_size hd.hp.le j g)
    (mul_nonneg (wt_nonneg hd.hp.le j) (wave_nonneg _)) (Trial.nonneg hd.hp.le _)
  calc
    _ = period * c * (wt h i * waveNorm (atSlot (waveJet f) i) *
        (wt h j * waveNorm (atSlot (waveJet g) j))) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left ht (mul_nonneg Meridian.positive.le hc.1)).trans_eq (by ring)

end Corner.FlatForm
