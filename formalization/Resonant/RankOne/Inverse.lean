module
public import Resonant.RankOne.Projection
public import Resonant.Folds.Chart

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

/-- Replace the normalized eigenvalue on the selected line by one. -/
def multiplier (p : X B) (a : ℝ) (v : X B) : Operator B :=
  ContinuousLinearMap.mul ℝ (X B) (1-p) + (a-1) • proj v

lemma multiplier_apply (p : X B) (a : ℝ) (v w : X B) :
    multiplier p a v w = (1-p)*w + (a-1) • (pair B v w • v) := rfl

def shift (p : X B) (a : ℝ) (v : X B) : Operator B :=
  ContinuousLinearMap.id ℝ _ - (S B).comp (multiplier p a v)

lemma shift_apply (p : X B) (a : ℝ) (v w : X B) :
    shift p a v w = w - S B (multiplier p a v w) := rfl

lemma shift_iff : shift p a v w = S B q ↔
    Forced p w (q + (a-1) • (pair B v w • v)) := by
  rw [shift_apply,multiplier_apply,Forced,sub_eq_iff_eq_add',← map_add,add_assoc,add_comm q,eq_comm]

lemma IsolatedLine.pair_shift (hs : IsolatedLine p a v k) (he : shift p a v w = S B q) :
    pair B v w = pair B v q := by
  have hh := forced_inner hs.mode.fixed (shift_iff.mp he)
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,hs.mode.unit,mul_one] at hh
  linarith only [hh]

lemma IsolatedLine.invertible (hs : IsolatedLine p a v k) : (shift p a v).IsInvertible := by
  apply fredholm0 one_pos
  · convert ((S_compact B).comp_clm (multiplier p a v)).neg using 1
    funext w
    rw [shift_apply,one_smul,sub_right_comm,sub_self,zero_sub]
    rfl
  intro w hw
  have he : shift p a v w = S B 0 := hw.trans (map_zero _).symm
  have hh := (hs.pair_shift he).trans (map_zero _)
  have hf := shift_iff.mp he
  rw [hh,zero_smul,smul_zero,add_zero] at hf
  have hb := hs.bound w 0 hh hf
  rw [map_zero,norm_zero,mul_zero] at hb
  exact emb_inj B ((norm_le_zero_iff.mp hb).trans (map_zero _).symm)

def green (p : X B) (a : ℝ) (v : X B) : Operator B :=
  (shift p a v).inverse.comp ((S B).comp (remove v))

lemma IsolatedLine.shift_green (hs : IsolatedLine p a v k) (q : X B) :
    shift p a v (green p a v q) = S B (remove v q) :=
  (hs.invertible.inverse_apply_eq.mp rfl).symm

lemma IsolatedLine.orth (hs : IsolatedLine p a v k) (q : X B) :
    pair B v (green p a v q) = 0 :=
  (hs.pair_shift (hs.shift_green q)).trans (remove_pair hs.mode.unit q)

lemma IsolatedLine.solve (hs : IsolatedLine p a v k) (q : X B) :
    Forced p (green p a v q) (remove v q) := by
  have he := shift_iff.mp (hs.shift_green q)
  rwa [hs.orth,zero_smul,smul_zero,add_zero] at he

lemma IsolatedLine.unique (hs : IsolatedLine p a v k)
    (hw : pair B v w = 0) (he : Forced p w (remove v q)) :
    w = green p a v q := by
  apply hs.invertible.injective
  rw [hs.shift_green,shift_iff,hw,zero_smul,smul_zero,add_zero]
  exact he

lemma IsolatedLine.estimate (hs : IsolatedLine p a v k) (q : X B) :
    ‖emb B (green p a v q)‖ ≤ k * ‖emb B q‖ :=
  (hs.bound _ _ (hs.orth q) (hs.solve q)).trans
    (mul_le_mul_of_nonneg_left (remove_emb hs.mode.unit _) hs.pos.le)


lemma IsolatedLine.shift_vec (hs : IsolatedLine p a v k) : shift p a v v = S B v := by
  rw [shift_iff,hs.mode.unit,one_smul,sub_smul,one_smul,add_sub_cancel]
  exact hs.mode.fixed

lemma IsolatedLine.full (hs : IsolatedLine p a v k) (q : X B) :
    (shift p a v).inverse (S B q) = green p a v q + pair B v q • v := by
  rw [hs.invertible.inverse_apply_eq,map_add,map_smul,hs.shift_vec,hs.shift_green,
    remove_apply,map_sub,map_smul,sub_add_cancel]

lemma IsolatedLine.inverse (hs : IsolatedLine p a v k) (w : X B) :
    (shift p a v).inverse w =
      w + (green p a v (multiplier p a v w) + pair B v (multiplier p a v w) • v) := by
  rw [← hs.full,hs.invertible.inverse_apply_eq,map_add,
    show shift p a v ((shift p a v).inverse (S B (multiplier p a v w))) = _
      from (hs.invertible.inverse_apply_eq.mp rfl).symm,shift_apply,sub_add_cancel]

end Corner.RankOne
