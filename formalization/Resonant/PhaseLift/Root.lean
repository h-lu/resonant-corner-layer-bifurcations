module
public import Resonant.PhaseIndex.Nullity

@[expose] public noncomputable section
namespace Corner.PhaseLift
open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
open MovingJet RadialJet BlockSpeed
variable {k n m j l : ℕ} {x y u w : E k} {Φ Ψ : E k → ℝ} {F G Q : E k → E k}
    {a b c d s t r A B C H ε δ η ρ p : ℝ} {J K : E k →L[ℝ] E k} {tor : Bool}
open EndCriteria DilateField
variable {z : E k} {W : E k → E k} {f : PhaseEnergy} {σ : Angles → E k}
    {P : PhaseCoords k} {i : Fin 3}

lemma inject (hs : 0 < s) : Function.Injective (fun x : E k => s • x) :=
  fun _ _ he => (smul_right_injective _ hs.ne') he

lemma root (hs : 0 < s) :
    x ∈ roots (actual s F) (r/s) ↔ s • x ∈ roots F r := by
  change (‖x‖ ≤ r/s ∧ s • F (s • x) = 0) ↔ ‖s • x‖ ≤ r ∧ F (s • x) = 0
  rw [DilateField.mem hs]
  simp [hs.ne']

lemma outside (hs : 0 < s) (z : E k) :
    BijOn (fun x => s • x) (roots (actual s F) (r/s) \ {z}) (roots F r \ {s • z}) := by
  refine ⟨fun x hx => ⟨(root hs).mp hx.1,fun he => hx.2 (inject hs he)⟩,
    (inject hs).injOn,fun y hy => ?_⟩
  have h : s • s⁻¹ • y = y := smul_inv_smul₀ hs.ne' _
  refine ⟨s⁻¹ • y,⟨(root hs).mpr (h.symm ▸ hy.1),?_⟩,h⟩
  intro hz
  apply hy.2
  rw [mem_singleton_iff] at hz ⊢
  rw [hz] at h
  exact h.symm

lemma inertia (hs : 0 < s) (h : Potential Φ F r) (hx : ‖x‖ ≤ r/s)
    (hi : FiniteInertia (fderiv ℝ (actual s F) x) n m) :
    FiniteInertia (fderiv ℝ F (s • x)) n m := by
  rw [df_actual (h.field _ ((DilateField.mem hs).mpr hx))] at hi
  exact (PhaseIndex.scale_iff (sq_pos_of_pos hs)).mp hi

lemma zero (hs : 0 < s) :
    actual s F x = 0 ↔ F (s • x) = 0 := by simp [actual,hs.ne']

end Corner.PhaseLift
