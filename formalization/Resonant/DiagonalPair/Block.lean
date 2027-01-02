module
public import Resonant.PairWindow.Stable

@[expose] public noncomputable section
namespace Corner.DiagonalPair
open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
open MovingJet RadialJet BlockSpeed
variable {k n m j l : ℕ} {x y u w : E k} {Φ Ψ : E k → ℝ} {F G Q : E k → E k}
    {a b c d s t r A B C H ε δ η ρ p : ℝ} {J K : E k →L[ℝ] E k} {tor : Bool}
open PairAxes PhaseIndex
variable {D : Axes k m n} {x₁ : E m} {x₂ : E n}

def block (D : Axes k m n) (b c : ℝ) : E k →L[ℝ] E k :=
  D.split.symm.toContinuousLinearMap.comp ((b • D.fst).prod (c • D.snd))

lemma apply (D : Axes k m n) (b c : ℝ) (x : E k) :
    block D b c x = D.join (b • D.fst x) (c • D.snd x) := rfl

lemma lower (D : Axes k m n) (hb : 2*a ≤ |b|) (hc : 2*a ≤ |c|) (ha : 0 < a) (x : E k) :
    2*a*‖x‖ ≤ ‖block D b c x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [apply,D.norm_join,norm_smul,norm_smul,mul_pow,D.norm_sq x,mul_add,
    Real.norm_eq_abs,Real.norm_eq_abs,mul_pow |b|,mul_pow |c|]
  gcongr

lemma form (D : Axes k m n) (b c : ℝ) (x : E k) :
    ⟪block D b c x,x⟫ = b*‖D.fst x‖^2 + c*‖D.snd x‖^2 := by
  rw [apply,D.inner_join,real_inner_smul_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]

lemma estimate (h : ‖J - block D b c‖ ≤ a) (x : E k) :
    |⟪J x,x⟫ - (b*‖D.fst x‖^2 + c*‖D.snd x‖^2)| ≤
      a * (‖D.fst x‖^2+‖D.snd x‖^2) := by
  have ht := (abs_real_inner_le_norm ((J-block D b c) x) x).trans
    (mul_le_mul_of_nonneg_right (((J-block D b c).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg _))) (norm_nonneg _))
  rwa [_root_.sub_apply,inner_sub_left,form,mul_assoc,← sq,D.norm_sq x] at ht

lemma trivial_kernel (hb : 2*a ≤ |b|) (hc : 2*a ≤ |c|) (ha : 0 < a)
    (h : ‖J - block D b c‖ ≤ a) : nullity J = 0 := by
  apply PhaseIndex.regular
  intro x hx
  have hh := ((J-block D b c).le_opNorm x).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  rw [_root_.sub_apply,hx,zero_sub,norm_neg] at hh
  by_contra he
  linarith [lower D hb hc ha x,mul_pos ha (norm_pos_iff.mpr he)]

end Corner.DiagonalPair
