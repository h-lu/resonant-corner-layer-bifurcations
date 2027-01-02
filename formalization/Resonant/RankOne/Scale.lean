module
public import Resonant.RankOne.Bounds
public import Resonant.Isolate.Motion

@[expose] public noncomputable section
namespace Corner.RankOne
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 320000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open Physical Nonlinear Folds Reduce Crossing Away Isolate
variable {B : Base N} {f g φ ψ : Field N} {u v w p q z : X B} {U F : Family N}
    {a b c k t ε : ℝ} {i j n : ℕ} {b₀ : Line} {V₀ : ℝ → X B}
variable {ι : Type} {R : Regime ι} {H : ℕ → ℝ} {τ : ι → ℝ} {L A₀ : ℝ}
   {I : ι → ℕ} {V₁ P₁ Q₁ W₁ : ι → X B} {α β κ : ι → ℝ} {flat : Bool}

/-- The right-hand side here is in the units of P, including its division by h. -/
def right (h : ℝ) (p : X B) (b : ℝ) (v : X B) : Operator B :=
  (h^2)⁻¹ • green p (b/h^2) v

structure LineAt (h : ℝ) (p : X B) (b : ℝ) (v : X B) (r : ℝ) : Prop where
  time : 0 < h
  gap : 0 < r
  line : IsolatedLine p (b/h^2) v (h^2/r)

lemma at_frame (hm : Margin B U h i b) (hu : UnitAt B U h i v) :
    LineAt h (potential B U h) (level B U i h) v (3*b/4) :=
  ⟨hm.reg.pos,by have := hm.pos; positivity,at_margin hm hu.fixed hu.norm⟩

namespace LineAt
variable (m : LineAt h p b v r)
include m

lemma unit : pair B v v = 1 := m.line.mode.unit
lemma orth (q : X B) : pair B v (right h p b v q) = 0 := by
  rw [right,smul_apply,map_smul,m.line.orth,smul_zero]

lemma solve (q : X B) : Forced p (right h p b v q) ((h^2)⁻¹ • remove v q) :=
  (m.line.solve q).smul _

lemma unique (hw : pair B v w = 0) (he : Forced p w ((h^2)⁻¹ • remove v q)) :
    w = right h p b v q := by
  rw [← map_smul] at he
  rw [m.line.unique hw he,map_smul,right,smul_apply]

lemma estimate (q : X B) : r * ‖emb B (right h p b v q)‖ ≤ ‖emb B q‖ := by
  have ht := m.time
  have hr := m.gap
  rw [right,smul_apply,map_smul,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (h^2)⁻¹)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (m.line.estimate q)
    (by positivity : 0 ≤ (h^2)⁻¹)) hr.le).trans_eq ?_
  field_simp

lemma equation (hp : p = pot (h^3) u) (q : X B) :
    Acts h u (right h p b v q) (remove v q) := by
  have ht := m.time
  have he := m.solve q
  rw [hp,acts_iff ht,smul_inv_smul₀ (pow_ne_zero _ ht.ne')] at he
  rwa [hp]

lemma identify (hp : p = pot (h^3) u) (hw : pair B v w = 0)
    (he : Acts h u w (remove v q)) : w = right h p b v q := by
  apply m.unique hw
  rw [hp,acts_iff m.time,smul_inv_smul₀ (pow_ne_zero _ m.time.ne')]
  exact he
end LineAt

end Corner.RankOne
