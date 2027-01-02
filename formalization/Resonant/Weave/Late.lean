module
public import Resonant.Weave.Early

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


def normAt (p : Probe M) (k : ℕ) (f : Piece N) :=
  ‖iteratedFDeriv ℝ k (p.view expo f) 0‖

def smoothAt (p : Probe M) (f : Piece N) :=
  ContDiffAt ℝ ∞ (p.view expo f) 0

lemma add_jet (hf : smoothAt p₀ f) (hg : smoothAt p₀ g) (k : ℕ) :
    normAt p₀ k (f+g) ≤ normAt p₀ k f + normAt p₀ k g := by
  unfold smoothAt at hf hg
  unfold normAt
  rw [show p₀.view expo (f+g) = p₀.view expo f + p₀.view expo g from rfl,
    iteratedFDeriv_add_apply (hf.of_le (by simp)) (hg.of_le (by simp))]
  exact norm_add_le ..

lemma sum_jet {I : Finset ℕ} (hf : ∀ i ∈ I, smoothAt p₀ (Y i)) (k : ℕ) :
    smoothAt p₀ (∑ i ∈ I, Y i) ∧ normAt p₀ k (∑ i ∈ I, Y i) ≤ ∑ i ∈ I, normAt p₀ k (Y i) := by
  induction I using Finset.induction_on with
  | empty =>
    rw [sum_empty,sum_empty]
    exact ⟨contDiffAt_const,by change ‖iteratedFDeriv ℝ k (0:Lens.Box N → ℝ) 0‖ ≤ 0; simp⟩
  | @insert i I hi ih =>
    rw [sum_insert hi,sum_insert hi]
    have ha := hf _ (mem_insert_self ..)
    obtain ⟨hb,hc⟩ := ih fun j hj => hf _ (mem_insert_of_mem hj)
    exact ⟨ContDiffAt.add ha hb,(add_jet ha hb k).trans (by gcongr)⟩

namespace Chosen
variable (H : Chosen M Y θ α)
include H

lemma late (p : Probe M) (hk : k ≤ j) (hl : l+1 ≤ j) (hm : j ≤ m) :
    normAt p k (block Y θ α m - block Y θ α j) ≤ 2*p.h^((l:ℝ)+2) := by
  let G := fun i => term Y θ i (α i)
  have he : block Y θ α m - block Y θ α j = ∑ i ∈ Finset.Ico j m, G i := by
    rw [block,block,add_sub_add_left_eq_sub,sum_Ico_eq_sub _ hm]
  rw [he]
  have h₁ (i) (_ : i ∈ Finset.Ico j m) : smoothAt p (G i) :=
    Weighted.smooth (H.term_cost i) p
  refine (sum_jet h₁ k).2.trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.Ico j m, weightN i * p.h^((l:ℝ)+2) := by
      refine sum_le_sum fun i hi => ?_
      have hs := (Finset.mem_Ico.mp hi).1
      have ha : (l:ℝ)+1 ≤ i := by exact_mod_cast hl.trans hs
      exact (H.estimate i p k (hk.trans hs)).trans (mul_le_mul_of_nonneg_left
        (p.anti (by linarith)) (weightN_pos _).le)
    _ ≤ _ := by
      rw [← sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (p.pow _).le
      rw [sum_Ico_eq_sub _ hm]
      have hh : 0 ≤ ∑ i ∈ Finset.range j, weightN i := sum_nonneg fun _ _ => (weightN_pos _).le
      linarith [weight_total m,weightN_pos m]

lemma tail (p : Probe M) (hk : k ≤ j) (hl : l+1 ≤ j) :
    normAt p k (full Y θ α - block Y θ α j) ≤ 2*p.h^((l:ℝ)+2) := by
  obtain ⟨m,he,hm⟩ := ((H.local_fin p.pos).and (eventually_ge_atTop j)).exists
  have hh : p.view expo (full Y θ α - block Y θ α j) =ᶠ[𝓝 0]
      p.view expo (block Y θ α m - block Y θ α j) :=
    (view_eq (L := expo) p he).sub (EventuallyEq.rfl)
  rw [normAt,(hh.iteratedFDeriv ℝ k).eq_of_nhds]
  exact H.late p hk hl hm

end Chosen

end Corner.Weave
