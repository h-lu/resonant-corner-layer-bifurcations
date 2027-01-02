module
public import Proofs.UpperShot
public import Proofs.Even
public import Proofs.Reduction

/-! The upper matched line and its whole-plane comparison properties. -/
@[expose] public noncomputable section
namespace Tangential
open Set
open scoped ContDiff

structure IsUpper (V : Line) : Prop where
  matched : MatchedLine V
  above : ∀ t, |t| < V t
  even : ∀ t, V (-t) = V t
  increasing : ∀ t, 0 < t → 0 < deriv V t

theorem upper_exists : ∃ V : Line, IsUpper V ∧ ∀ t, V t ≤ |t| + 2 := by
  obtain ⟨u,v,h0,hb,h1,h2⟩ := Upper.half_line
  let w := fun t : ℝ => u t + t
  let V := fun t : ℝ => w |t|
  have he := even_extension (u := w) (v := fun t => v t + 1) (g := fun t => (2*t+u t)*u t)
    (by simp [h0]) (fun t ht => (h1 t ht).add (hasDerivAt_id' t))
    (fun t ht => (h2 t ht).add_const _)
  have hd : ∀ t, HasDerivAt (deriv V) (V t ^ 2 - t ^ 2) t := by
    intro t
    rw [show V t ^ 2 - t ^ 2 = (2*|t| + u |t|)*u |t| by
      dsimp [V,w]; nlinarith [sq_abs t]]
    exact he.2.2 _
  have hc : ContDiff ℝ ∞ V := smooth_system (fun t => (he.1 t).hasDerivAt) hd
  have hp : ∀ t, |t| < V t := fun t => lt_add_of_pos_left _ (hb _ (abs_nonneg t)).1
  refine ⟨V,⟨⟨hc.of_le (by simp),fun t => ?_,2,fun t => ?_⟩,hp,fun t => ?_,fun t ht => ?_⟩,
    fun t => ?_⟩
  · rw [(hd t).deriv]; ring
  · dsimp [V,w]
    rw [add_sub_cancel_right,abs_of_pos (hb _ (abs_nonneg t)).1]
    exact (hb _ (abs_nonneg t)).2
  · simp [V]
  · have hz : deriv V 0 = 0 := by simpa [h0] using he.2.1 0 le_rfl
    obtain ⟨s,hs,heq⟩ := mv_step (v := fun t => V t ^ 2 - t ^ 2) (fun t _ => hd t) ht
    have hp' := hp s
    rw [abs_of_pos hs.1] at hp'
    have hsq : 0 < V s ^ 2 - s ^ 2 := by nlinarith [hs.1]
    nlinarith [mul_pos ht hsq]
  · dsimp [V,w]
    linarith [(hb _ (abs_nonneg t)).2]

namespace IsUpper
variable {V : Line} (hV : IsUpper V)
include hV
lemma pos (s : ℝ) : 0 < V s := (abs_nonneg _).trans_lt (hV.above s)
lemma smooth : ContDiff ℝ ∞ V := hV.matched.smooth
lemma continuous : Continuous V := hV.matched.1.continuous
lemma mono : StrictMonoOn V (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) hV.continuous.continuousOn
  rw [interior_Ici]
  exact hV.increasing
lemma abs_eq (s : ℝ) : V |s| = V s := by
  rcases le_total 0 s with hs|hs
  · rw [abs_of_nonneg hs]
  · rw [abs_of_nonpos hs,hV.even]
lemma minimum (s : ℝ) : V 0 ≤ V s := by
  rw [← hV.abs_eq s]
  exact hV.mono.monotoneOn self_mem_Ici (abs_nonneg _) (abs_nonneg s)
lemma lt_abs {s t : ℝ} (h : |s| < |t|) : V s < V t := by
  rw [← hV.abs_eq s,← hV.abs_eq t]
  exact hV.mono (abs_nonneg _) (abs_nonneg _) h
end IsUpper

end Tangential

