module
public import Resonant.Weave.Finite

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


lemma higher_zero (hu : Cost (id : Probe M → Probe M) expo 0 u)
    (hz : ∀ᶠ h in 𝓝[>] (0:ℝ), atH h u = 0) (hA : 0 ≤ A) :
    Cost (id : Probe M → Probe M) expo A u := by
  obtain ⟨r,hr,he⟩ := (nhdsGT_basis 0).mem_iff.mp hz
  refine ⟨fun p => p.pow _,Weighted.smooth hu,fun k => ?_⟩
  obtain ⟨C,hC,hb⟩ := hu.tame.bound k
  have hp := Real.rpow_pos_of_pos hr A
  refine ⟨C/r^A,by positivity,fun p => ?_⟩
  rcases lt_or_ge p.h r with h|h
  · have ha : p.view expo u =ᶠ[𝓝 0] 0 :=
      view_eq (g := 0) p ((isOpen_Ioo.eventually_mem (show p.h ∈ Set.Ioo 0 r from
        ⟨p.pos,h⟩)).mono fun _ hx => he hx)
    change ‖iteratedFDeriv ℝ k (p.view expo u) 0‖ ≤ C/r^A * p.h^A
    rw [(ha.iteratedFDeriv ℝ k).eq_of_nhds]
    simp
    exact div_pos hC hp |>.le |> fun ht => mul_nonneg ht (p.pow A).le
  refine (hb p).trans ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ hp]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr.le h hA) hC.le

lemma telescope (hy : Global M Y) (hl : l ≤ j) :
    Cost (id : Probe M → Probe M) expo (l+2) (Y j - Y l) := by
  induction j, hl using Nat.le_induction with
  | base => rw [sub_self]; exact Cost.zero _ _ _
  | succ j hj ih =>
    rw [← sub_add_sub_cancel _ (Y j)]
    exact ((hy j).2.2.lower (by gcongr)).add ih

lemma Chosen.early (H : Chosen M Y θ α) (hl : l ≤ j) :
    Cost (id : Probe M → Probe M) expo (l+2) (block Y θ α j - Y l) := by
  rw [← sub_add_sub_cancel _ (Y j)]
  refine (higher_zero ((H.block_cost j).sub (H.series j).1) ?_ (by positivity)).add
    (Weave.telescope H.series hl)
  filter_upwards [H.telescope j] with h hh
  change atH h (block Y θ α j) - atH h (Y j) = 0
  rw [hh,sub_self]

end Corner.Weave
