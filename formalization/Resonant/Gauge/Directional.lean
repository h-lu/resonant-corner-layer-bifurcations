module
public import Resonant.Whorl.Branches

@[expose] public noncomputable section
namespace Corner.Gauge
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Outside RefBuild Mobile Shore Sample NormalODE
variable {ι κ X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {x : X} {f : X → Y} {g : Y → Z} {a : ι → X} {F : ι → X → Y}
  {G : ι → Y → Z} {H : ι → X → Z} {w : ι → ℝ} {i j k n : ℕ} {C D : ℝ}


/-- Uniform boundedness in the last slot, retaining the weight. -/
lemma assemble [CompleteSpace X] (hw : ∀ i, 0 < w i)
    (h : ∀ i, ContDiffAt ℝ ∞ (F i) (a i))
    (hd : ∀ e : X, ∃ C > 0, ∀ i, ‖iteratedFDeriv ℝ k
      (fun z => fderiv ℝ (F i) z e) (a i)‖ ≤ C * w i) :
    ∃ C > 0, ∀ i, ‖iteratedFDeriv ℝ (k+1) (F i) (a i)‖ ≤ C * w i := by
  let R := {u : Fin k → X // 0 < ∏ j, ‖u j‖}
  let T (i) := iteratedFDeriv ℝ k (fderiv ℝ (F i)) (a i)
  let A (z : ι × R) := T z.1 z.2.val
  let v (z : ι × R) := w z.1 * ∏ j, ‖z.2.val j‖
  have hv (z) : 0 < v z := mul_pos (hw _) z.2.property
  have ht (e : X) : ∃ C, ∀ z : ι × R, ‖A z e‖ ≤ C * v z := by
    obtain ⟨C,_,hc⟩ := hd e
    refine ⟨C,fun z => ?_⟩
    let B : (X →L[ℝ] Y) →L[ℝ] Y := ContinuousLinearMap.apply ℝ Y e
    let D := iteratedFDeriv ℝ k (B ∘ fderiv ℝ (F z.1)) (a z.1)
    have hh : ‖D‖ ≤ C * w z.1 := hc z.1
    have he : D z.2.val = A z e := by
      unfold D
      rw [B.iteratedFDeriv_comp_left ((h z.1).fderiv_right (m := ∞) (by simp)) (by simp)]
      rfl
    unfold v
    rw [← he,← mul_assoc]
    exact (D.le_opNorm _).trans (mul_le_mul_of_nonneg_right hh (by positivity))
  obtain ⟨C,hC,hc⟩ := weighted_op hv A ht
  refine ⟨C,hC,fun i => ?_⟩
  rw [← norm_iteratedFDeriv_fderiv]
  refine ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg hC.le (hw i).le) fun u => ?_
  rcases (show 0 ≤ ∏ j, ‖u j‖ by positivity).eq_or_lt with hu|hu
  · exact ((T i).le_opNorm u).trans (by rw [← hu,mul_zero,mul_zero])
  rw [mul_assoc]
  exact hc (i,⟨u,hu⟩)

lemma bound_jets [CompleteSpace X] {O K : Set X} {m : ℤ} {V : X → Line}
    (h : Bound O m V) (hk : K ⊆ O) (hc : IsCompact K) (k : ℕ) :
    ∃ C > 0, ∀ x ∈ K, ∀ s, ‖iteratedFDeriv ℝ k (fun y => V y s) x‖ ≤ C*(1+|s|)^m := by
  induction k generalizing V with
  | zero =>
    simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using h.weight hk hc
  | succ k ih =>
    let a : K × ℝ → X := fun z => z.1.val
    let F : K × ℝ → X → ℝ := fun z y => V y z.2
    have hh (i : K × ℝ) : ContDiffAt ℝ ∞ (F i) (a i) :=
      h.reg.at_s (hk i.1.property) _
    have hd (e : X) : ∃ C > 0, ∀ i : K × ℝ, ‖iteratedFDeriv ℝ k
        (fun y => fderiv ℝ (F i) y e) (a i)‖ ≤ C*(1+|i.2|)^m := by
      obtain ⟨C,hC,hc⟩ := ih (h.dir e)
      exact ⟨C,hC,fun i => hc _ i.1.property _⟩
    obtain ⟨C,hC,hb⟩ := assemble (w := fun i : K × ℝ => (1+|i.2|)^m)
      (fun _ => by positivity) hh hd
    exact ⟨C,hC,fun x hx s => hb (⟨x,hx⟩,s)⟩


end Corner.Gauge
