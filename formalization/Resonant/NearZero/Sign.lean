module
public import Resonant.NearZero.Root

@[expose] public noncomputable section
namespace Corner.NearZero
open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
open MovingJet RadialJet BlockSpeed
variable {k n m j l : ℕ} {x y u w : E k} {Φ Ψ : E k → ℝ} {F G Q : E k → E k}
    {a b c d s t r A B C H ε δ η ρ p : ℝ} {J K : E k →L[ℝ] E k} {tor : Bool}
open DilateField PhaseIndex
variable {W : E k → E k} {z : E k}

lemma quadratic (h : ‖J - scalar k a‖ ≤ ε) (x : E k) :
    |⟪J x,x⟫ - a*‖x‖^2| ≤ ε*‖x‖^2 := by
  have hh := (abs_real_inner_le_norm ((J - scalar k a) x) x).trans
    (mul_le_mul_of_nonneg_right (((J - scalar k a).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg _))) (norm_nonneg _))
  rw [_root_.sub_apply,inner_sub_left,scalar_apply,real_inner_smul_left,
    real_inner_self_eq_norm_sq,mul_assoc,sq] at hh
  simpa only [sq] using hh

lemma positive (hs : Sym J) (ha : 0 < a) (h : ‖J - scalar k a‖ ≤ a/2) :
    FiniteInertia J 0 0 := by
  apply PhaseIndex.positive hs
  intro z hz
  linarith [(abs_le.mp (quadratic h z)).1,
    mul_pos ha (sq_pos_of_pos (norm_pos_iff.mpr hz))]

lemma negative (hs : Sym J) (ha : 0 < a) (h : ‖J - scalar k (-a)‖ ≤ a/2) :
    FiniteInertia J k 0 := by
  apply PhaseIndex.negative hs
  intro z hz
  linarith [(abs_le.mp (quadratic h z)).2,
    mul_pos ha (sq_pos_of_pos (norm_pos_iff.mpr hz))]

lemma sym_factor (hs : Sym (c • J)) (hc : 0 < c) : Sym J := by
  have he := sym_smul hs c⁻¹
  rwa [inv_smul_smul₀ hc.ne'] at he

lemma factor (h : DilateField.Data Φ W F G r ε) (hx : ‖x‖ < r) :
    Sym (fderiv ℝ F x) ∧ ∀ n m, FiniteInertia (fderiv ℝ F x) n m →
      FiniteInertia (fderiv ℝ W x) n m := by
  obtain ⟨c,hc,rfl⟩ := h.factor
  have hd : fderiv ℝ (c • F) x = c • fderiv ℝ F x :=
    (((h.smooth _ hx.le).differentiableAt (by simp)).hasFDerivAt.const_smul c).fderiv
  have hs := symmetric h.potential hx
  rw [hd] at hs ⊢
  exact ⟨sym_factor hs hc,fun _ _ hi => scale hi hc⟩

lemma eq_zero (h : DilateField.Data Φ W F G r ε) (x : E k) :
    W x = 0 ↔ F x = 0 := by
  obtain ⟨c,hc,rfl⟩ := h.factor
  simp [hc.ne']

end Corner.NearZero
