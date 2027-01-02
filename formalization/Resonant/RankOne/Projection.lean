module
public import Resonant.Isolate.Orthogonal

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

/-- Normalized resolvent and an orthogonal estimate, with a loss measured
in the same units as the normalized potential. -/
structure IsolatedLine (p : X B) (a : ℝ) (v : X B) (k : ℝ) : Prop where
  mode : Simple p a v
  pos : 0 < k
  bound : ∀ w q, pair B v w = 0 → Forced p w q → ‖emb B w‖ ≤ k*‖emb B q‖

lemma at_margin (hm : Margin B U h i b) (hv : Fixed (potential B U h) (reduced B U i h) v)
    (hn : pair B v v = 1) :
    IsolatedLine (potential B U h) (reduced B U i h) v (h^2/(3*b/4)) := by
  have hb := hm.pos
  have hh := hm.reg.pos
  have hs := hm.simple hv hn
  refine ⟨hs,by positivity,fun w q hw hq => ?_⟩
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
  exact orth_bound hm.reg hs hm.away (by positivity) hw hq

abbrev Operator (B : Base N) := X B →L[ℝ] X B

def proj (v : X B) : Operator B := (pair B v).smulRight v
def remove (v : X B) : Operator B := ContinuousLinearMap.id ℝ _ - proj v

lemma proj_apply (v w : X B) : proj v w = pair B v w • v := rfl
lemma remove_apply (v w : X B) : remove v w = w - pair B v w • v := rfl

lemma remove_pair (hv : pair B v v = 1) (w : X B) : pair B v (remove v w) = 0 :=
  residual_orth hv w

lemma remove_eq (hw : pair B v w = 0) : remove v w = w := by
  rw [remove_apply,hw,zero_smul,sub_zero]

lemma remove_emb (hv : pair B v v = 1) (w : X B) :
    ‖emb B (remove v w)‖ ≤ ‖emb B w‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← pair_self,← pair_self,remove_apply]
  simp only [map_sub,sub_apply,map_smul,smul_apply,smul_eq_mul,hv,Folds.pair_comm w v]
  nlinarith only [sq_nonneg (pair B v w)]

lemma forced_inner (hv : Fixed p a v) (hw : Forced p w q) :
    pair B v q = a * pair B v w := by
  have he := S_symmetric ((1-p)*v + a • v) ((1-p)*w + q)
  rw [hv,hw,map_add,map_add,add_apply,map_smul,smul_apply,smul_eq_mul,pair_mul] at he
  exact add_left_cancel he

lemma forced_sub_proj (hv : Fixed p a v) (hw : Forced p w q) :
    Forced p (remove v w) (remove v q) := by
  have hv' : Forced p v (a • v) := hv
  rw [remove_apply,remove_apply,forced_inner hv hw,mul_comm a,← smul_smul]
  exact hw.sub (hv'.smul _)

end Corner.RankOne
