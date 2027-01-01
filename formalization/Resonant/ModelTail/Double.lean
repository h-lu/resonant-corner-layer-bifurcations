module
public import Resonant.ModelTail.Power

@[expose] public noncomputable section
namespace Corner.ModelTail
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {F G : Line} {a b C h z x t k : ℝ} {i j n m l : ℕ} {α β : ℂ}
  {f g u w : Wave} {p q : Plane} {I J : Axis}
open Words
variable {d e : Letter} {s r : List Letter} {P Q : Strip.Field}
variable {y y' : H} {c : ℝ} {T U : Words.Pairing}
open Away
variable {ι : Type} {R : Regime ι} {A D : ι → Words.Pairing}
  {B K : ι → ℝ} {Y W : ι → Wave} {χ : ι → ℂ} {E : ι → Strip.Field}
variable {H₁ H₂ : ι → Wave → ℂ}
variable {δ : ℝ}


def second (n : ℕ) (f : Wave) (T : Words.Pairing) :=
  2 * T (up (n+1) f) (up (n+1) f) - T (up (n+1) (up (n+1) f)) f -
    T f (up (n+1) (up (n+1) f))

lemma second_cell (hP : Words.Multiplier P) (n : ℕ) (I J : Axis) (hf : rapidWave f) :
    second n f (cell P I J) =
      2 * rate n I * rate n J * cell P 0 0 (up n f) (up n f) := by
  have ha := first hP n I J hf (up_rapid (n+1) hf)
  have hb := first hP n I J (up_rapid (n+1) hf) hf
  have hc := first hP n 0 J (up_rapid n hf) hf
  have hd := first hP n I 0 hf (up_rapid n hf)
  rw [up_comm (n+1) n] at ha hb
  rw [show rate n 0 = 0 by simp [rate],zero_mul] at hc hd
  unfold second
  linear_combination ha - hb - rate n I * hc + rate n J * hd

lemma second_bracket (n : ℕ) (f : Wave) : second n f bracket = 0 := by
  simp only [second,slide]
  ring

lemma second_patch (hd : Valid M h) (S : Scale) (hf : rapidWave f) (n : ℕ) :
    (∑ i, ∑ j, second n f (cell (Strip.correction S M h i j) i j)) =
    2 * ((n:ℂ)+1)^2 * cell (Strip.correction S M h 1 1) 0 0 (up n f) (up n f) := by
  simp only [fun i j => second_cell (simple (hd.corrected S i j)) n i j hf]
  simp [rate]
  exact Or.inl (by ring)

open GraphBounds in
lemma second_discrepancy (hv : Calibrated v) (hd : Valid M h) (hs : S.L.potential = v.lower)
    (hf : rapidWave f) (n : ℕ) (a : ℝ) :
    second n f (discrepancy v M h a) = 2 * ((n:ℂ)+1)^2 *
      (bracket (up n f) (up n f) +
       cell (Strip.correction S M h 1 1) 0 0 (up n f) (up n f)) := by
  have hu := up_rapid (n+1) hf
  have hw := up_rapid (n+1) hu
  have ht : Words.Multiplier (GraphBounds.wall S 0) := by
    exact Words.confining S
  have he : second n f (discrepancy v M h a) =
      second n f (cell 1 1 1) + (((h*M.ρ)^2:ℝ):ℂ) * second n f (cell 1 2 2) -
        (a:ℂ) * second n f bracket +
        (∑ i, ∑ j, second n f (cell (Strip.correction S M h i j) i j)) +
        2 * second n f (cell (GraphBounds.wall S 0) 0 0) := by
    simp only [second,decompose hv hd hs hu hu,decompose hv hd hs hw hf,
      decompose hv hd hs hf hw,basic,Finset.sum_sub_distrib,← Finset.mul_sum]
    ring
  rw [he,second_bracket,second_cell Words.one n 1 1 hf,second_cell Words.one n 2 2 hf,
    second_cell ht n 0 0 hf,second_patch hd S hf,cell_one]
  simp [rate,show ∀ g : Wave, part 0 g = g from fun g => rfl]
  ring

end Corner.ModelTail
