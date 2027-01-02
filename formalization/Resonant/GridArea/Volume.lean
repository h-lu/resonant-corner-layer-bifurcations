module
public import Resonant.GridArea.Tile

@[expose] public noncomputable section
namespace Corner.GridArea
open Set Filter Topology MeasureTheory
open scoped Classical ContDiff
set_option autoImplicit false
set_option maxHeartbeats 420000
open Centers (admissible)
open ModeRank (level grid Listed)
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {n m i j k : ℕ} {σ τ : Bool} {z : ℤ × ℤ}
  {h ρ a b c t u x y r s A C K D R ε : ℝ}
open GridSign (Shell point)
open Metric
open scoped Real ENNReal
variable {X : Type} [NormedAddCommGroup X] [MeasureSpace X] [BorelSpace X]
  {f : ℝ → ℝ} {i₀ j₀ : ℤ} {w : ℤ × ℤ}

def neg (M : Cylinder) (L : Levels) (h : ℝ) := grid M L h (Iio 0)

def region (T : Tile M X f) (L : Levels) (h : ℝ) := ⋃ z ∈ neg M L h, T.cell z

lemma Tile.mass_union (T : Tile M X f) (H : Shell v M L K h) :
    volume (region T L h) = ENNReal.ofReal ((neg M L h).ncard * M.ρ) := by
  have hf : (neg M L h).Finite := H.spec.finite bddAbove_Iio
  have he : region T L h = ⋃ z ∈ hf.toFinset, T.cell z := by simp [region]
  have hd : (↑hf.toFinset : Set (ℤ × ℤ)).PairwiseDisjoint T.cell := by
    rw [hf.coe_toFinset]
    intro z hz w hw he
    exact T.disjoint z w hz.1 hw.1 he
  rw [he,measure_biUnion_finset hd (fun z _ => T.meas z)]
  simp only [T.mass,Finset.sum_const,nsmul_eq_mul,Set.ncard_eq_toFinset_card _ hf,
    ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]

lemma Tile.bounds (T : Tile M X f) (H : Shell v M L K h)
    (hd : D = K+(M.ρ+1)) (hs : D ≤ Real.sqrt v.a/h)
    (hf : ∀ r ≥ 0, 0 ≤ f r) :
    f (Real.sqrt v.a/h-D) ≤ (neg M L h).ncard * M.ρ ∧
    (neg M L h).ncard * M.ρ ≤ f (Real.sqrt v.a/h+D) := by
  have hl : ball (0:X) (Real.sqrt v.a/h-D) ⊆ region T L h := by
    intro x hx
    rw [mem_ball_zero_iff] at hx
    obtain ⟨z,hz,he⟩ := T.cover x
    have hh := (abs_le.mp (T.close z hz x he)).1
    exact mem_biUnion (H.grid_in hz (by linarith)) he
  have hu : region T L h ⊆ ball (0:X) (Real.sqrt v.a/h+D) := by
    intro x hx
    obtain ⟨z,hz,he⟩ := mem_iUnion₂.mp hx
    rw [mem_ball_zero_iff]
    have hh := (abs_le.mp (T.close z hz.1 x he)).2
    linarith [H.grid_out hz]
  have he := measure_mono (μ := volume) hl
  have hg := measure_mono (μ := volume) hu
  have hp : 0 ≤ Real.sqrt v.a/h+D := by linarith [H.rho,H.size]
  rw [T.size _ (sub_nonneg.mpr hs),T.mass_union H, ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (Nat.cast_nonneg _) H.rho.le)] at he
  rw [T.size _ hp,T.mass_union H, ENNReal.ofReal_le_ofReal_iff (hf _ hp)] at hg
  exact ⟨he,hg⟩

end Corner.GridArea
