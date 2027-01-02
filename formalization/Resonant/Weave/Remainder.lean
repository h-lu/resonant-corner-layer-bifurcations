module
public import Resonant.Weave.Late

@[expose] public noncomputable section
namespace Corner.Weave
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Outside RefBuild Mobile Shore Sample NormalODE
variable {N : ℕ} {d e : Data N} {x y : E N} {s t r : ℝ} {i j k m : ℕ}
    {p q : Field N} {ι κ X : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]

open Gauge OuterPath Lens Finset
variable {M : Setup N} {L L' A B : ℝ} {v : Normal} {R : Whorl.Branches M.P v}
variable {b : ι → Probe M} {p₀ : Probe M} {f g u w : Piece N}
variable {θ : Line} {α : ℕ → ℝ} {Y Z : ℕ → Piece N} {a h : ℝ}
variable {n l : ℕ}


namespace Chosen
variable (H : Chosen M Y θ α)
include H

lemma remainder (l : ℕ) :
    Cost (id : Probe M → Probe M) expo (l+2) (full Y θ α - Y l) := by
  refine ⟨fun p => p.pow _,fun p => (H.smooth p).sub (Weighted.smooth (H.series l).1 p),
    fun k => ?_⟩
  let j := k+l+1
  have h₁ := H.early (l := l) (j := j) (by unfold j; omega)
  obtain ⟨C,hC,hb⟩ := Weighted.bound h₁ k
  refine ⟨2+C,by positivity,fun p => ?_⟩
  have hs : smoothAt p (full Y θ α - block Y θ α j) :=
    (H.smooth p).sub (Weighted.smooth (H.block_cost j) p)
  have he : smoothAt p (block Y θ α j - Y l) := Weighted.smooth h₁ p
  rw [← sub_add_sub_cancel _ (block Y θ α j),add_mul]
  exact (add_jet hs he k).trans (add_le_add
    (H.tail p (by unfold j; omega) (by unfold j; omega)) (hb p))

lemma bound : Cost (id : Probe M → Probe M) expo 0 (full Y θ α) := by
  rw [← sub_add_cancel (full Y θ α) (Y 0)]
  exact ((H.remainder 0).lower (by norm_num)).add (H.series 0).1

lemma error (A : ℝ) : Cost (id : Probe M → Probe M) expo A (residualOf (full Y θ α)) := by
  obtain ⟨l,hl⟩ := exists_nat_gt (A+1)
  have ht := (H.series l).1.perturb H.bound expo_pos.le le_rfl (H.remainder l)
  rw [← sub_add_cancel (residualOf (full Y θ α)) (residualOf (Y l))]
  exact (ht.lower (by linarith)).add ((H.series l).2.1.lower (by linarith))

end Chosen

end Corner.Weave
