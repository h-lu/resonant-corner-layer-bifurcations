module
public import Resonant.MovingJet.Plane

@[expose] public noncomputable section
namespace Corner.DilateField
open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
open MovingJet RadialJet BlockSpeed
variable {k n m j l : ℕ} {x y u w : E k} {Φ Ψ : E k → ℝ} {F G Q : E k → E k}
    {a b c d s t r A B C H ε δ η ρ p : ℝ} {J K : E k →L[ℝ] E k} {tor : Bool}

def pull (s : ℝ) (Φ : E k → ℝ) (x : E k) := Φ (s • x)

def actual (s : ℝ) (F : E k → E k) (x : E k) := s • F (s • x)

def stretch (s : ℝ) (F : E k → E k) (x : E k) := (s^3)⁻¹ • F (s • x)

def base (Q : E k → E k) (a : ℝ) (x : E k) := a • x + Q x

lemma fderiv_base (a : ℝ) (hQ : ContDiff ℝ ∞ Q) (x : E k) :
    fderiv ℝ (base Q a) x = scalar k a + fderiv ℝ Q x :=
  ((scalar k a).hasFDerivAt.add ((hQ.differentiable (by simp) x).hasFDerivAt)).fderiv

lemma gradient_pull (s : ℝ) (h : ContDiffAt ℝ ∞ Φ (s • x)) :
    gradient (pull s Φ) x = s • gradient Φ (s • x) := by
  apply ext_inner_right ℝ
  intro z
  have hd := (h.differentiableAt (by simp)).hasFDerivAt.comp x (scalar k s).hasFDerivAt
  rw [inner_gradient_left,real_inner_smul_left,inner_gradient_left,
    show fderiv ℝ (pull s Φ) x = _ from hd.fderiv,ContinuousLinearMap.comp_apply,
    scalar_apply,map_smul,smul_eq_mul]

lemma derivative (h : ContDiffAt ℝ ∞ F (s • x)) (a : ℝ) :
    fderiv ℝ (fun y => a • F (s • y)) x = (a*s) • fderiv ℝ F (s • x) := by
  have hh := ((h.differentiableAt (by simp)).hasFDerivAt.comp x (scalar k s).hasFDerivAt).const_smul a
  erw [hh.fderiv]
  ext1 y
  rw [_root_.smul_apply,ContinuousLinearMap.comp_apply,scalar_apply,map_smul,smul_smul]
  rfl

lemma df_actual (h : ContDiffAt ℝ ∞ F (s • x)) :
    fderiv ℝ (actual s F) x = s^2 • fderiv ℝ F (s • x) := by
  rw [sq]
  exact derivative h s

lemma df_stretch (hs : 0 < s) (h : ContDiffAt ℝ ∞ F (s • x)) :
    fderiv ℝ (stretch s F) x = (s^2)⁻¹ • fderiv ℝ F (s • x) := by
  rw [show (s^2)⁻¹ = (s^3)⁻¹ * s by field_simp]
  exact derivative h _

lemma scaling (hs : 0 < s) (F : E k → E k) :
    actual s F = (s^4) • stretch s F := by
  ext1 x
  rw [actual,Pi.smul_apply,stretch,smul_smul,show s^4*(s^3)⁻¹ = s by field_simp]

lemma mem (hs : 0 < s) : ‖s • x‖ ≤ r ↔ ‖x‖ ≤ r/s := by
  rw [norm_smul,Real.norm_of_nonneg hs.le,le_div_iff₀' hs]

lemma mem_strict (hs : 0 < s) : ‖s • x‖ < r ↔ ‖x‖ < r/s := by
  rw [norm_smul,Real.norm_of_nonneg hs.le,lt_div_iff₀' hs]

end Corner.DilateField
