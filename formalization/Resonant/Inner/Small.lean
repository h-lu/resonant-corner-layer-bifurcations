module
public import Resonant.Separation.Assembly

@[expose] public noncomputable section
namespace Corner.Inner
open Set Filter Topology Metric
open scoped Classical NNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 500000
open MeasureTheory TopologicalSpace Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
open Directional Separation
open scoped RealInnerProductSpace
variable {N : ℕ} {B : Base N} {d : Data N} {D : Set (E N)} {U V : Family N}
  {φ g : Field N} {w v : X B} {χ : RealChart N} {H L A T p K P W M a b c r t s h x y : ℝ}
  {ι : Type} {R : Regime ι} {f : ι → RealPath N}

def Captures (d : Data N) (U : Family N) (χ : RealChart N)
    (H t a : ℝ) :=
  ∀ g, Solves d (timeH H t) g → SupLE d (g - U (timeH H t)) a →
    ∃ y, y^2 = -χ.m t ∧ Same d g (χ.u t y)

lemma solve_graph (q : Slice B d U χ H L T t) (hd : Geometry d)
    (hg : Solves d (timeH H t) g) (hw : Realizes B (diff U (timeH H t) g) w) :
    let v := vecD B χ t
    let e := errD B d U H t
    FixedGraph (opD B d U χ H t) v e (pair B v w) w ∧
      scalar (χ.b t) v e w (pair B v w) = 0 := by
  have hu := q.common.classical.mpr q.regular.field
  have hc := diff_classical (B := ⟨d,hd⟩) hg hu
  have ha : Acts (B := q.physical) (timeH H t) q.regular.spectrum.base w
      (-(errD B d U H t + w^2)) := by
    refine Acts.of_classical q.time (q.common.classical.mp hc) q.regular.spectrum.base_eq hw ?_
    intro z hz
    have hx := q.common.domain.symm ▸ hz
    have he := (diff_solves (B := ⟨d,hd⟩) (U := U) hg).2.2 z hx
    rw [lift_identity (B := ⟨d,hd⟩) q.time hu hc (subset_closure hx)] at he
    have ht := (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ q.time.ne')
    rw [← q.common.apply]
    change ↥B.d.closed at z
    change P d _ _ _ _ = -(errD B d U H t z + w z ^ 2)
    rw [← hw z,← q.err_real z]
    exact eq_neg_of_add_eq_zero_left ht
  have hi := (q.isolation (v := vecD B χ t) q.vec_real).back q.regular.potential ha
  dsimp only
  rw [q.op_eq]
  simp only [scalar,show pair q.physical = pair B from pair_alter q.mean] at hi ⊢
  exact hi

lemma contract {A₁ : Operator B} {u : X B} (h : ‖A₁‖ * b < 1/2)
    (hw : ‖w‖ ≤ b) (hv : ‖v‖ ≤ b)
    (h₁ : w + A₁ (w^2) = u) (h₂ : v + A₁ (v^2) = u) : w = v := by
  have he : w-v = A₁ ((v+w)*(v-w)) := by
    rw [← sq_sub_sq,map_sub]
    exact sub_eq_sub_iff_add_eq_add.mpr ((h₁.trans h₂.symm).trans (add_comm ..))
  by_contra! hn
  have hs : ‖w-v‖ ≤ ‖A₁‖ * ((b+b)*‖w-v‖) := by
    calc
      _ = ‖A₁ ((v+w)*(v-w))‖ := congrArg norm he
      _ ≤ _ := (A₁.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        ((norm_mul_le ..).trans (mul_le_mul ((norm_add_le ..).trans (add_le_add hv hw))
          (norm_sub_rev _ _).le (norm_nonneg _) (by linarith [norm_nonneg v]))) (norm_nonneg _))
  rw [← mul_assoc,mul_add] at hs
  exact (mul_lt_of_lt_one_left (norm_sub_pos_iff.mpr hn) (by linarith only [h] :
    ‖A₁‖ * b + ‖A₁‖ * b < 1)).not_ge hs

lemma capture (q : Slice B d U χ H L T t) (hd : Geometry d)
    (hb : 0 ≤ c) (hcb : c ≤ b) (ha : a ≤ H^T) (hc : ‖opD B d U χ H t‖ * b < 1/2)
    (hp : ‖pair B (vecD B χ t)‖ * c ≤ a)
    (hw : ∀ x, |x| ≤ a → ‖waveD B χ t x‖ ≤ b) :
    Captures d U χ H t (timeH H t * c) := by
  intro g hg he
  let f := diff U (timeH H t) g
  let w := restrict B f
  have hreg := diff_classical (B := ⟨d,hd⟩) hg (q.common.classical.mpr q.regular.field)
  have hr : Realizes B f w := restrict_real (fun _ hy =>
    (hreg.1 _ (q.closed.symm ▸ hy)).continuousAt.continuousWithinAt)
  have hsmall : ‖w‖ ≤ c := by
    refine (ContinuousMap.norm_le _ hb).mpr fun y => ?_
    rw [← hr y,show f = diff U (timeH H t) g from rfl,diff,Pi.smul_apply,norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr q.time).le,inv_mul_le_iff₀ q.time]
    exact he _ (q.closed.symm ▸ y.2)
  let x := pair B (vecD B χ t) w
  have hx : |x| ≤ a := ((pair B (vecD B χ t)).le_opNorm w).trans
    ((mul_le_mul_of_nonneg_left hsmall (norm_nonneg _)).trans hp)
  have hx' := hx.trans ha
  obtain ⟨h₁,h₂⟩ := solve_graph q hd hg hr
  obtain ⟨h₃,h₄⟩ := q.fixed hx'
  have h₅ : w = waveD B χ t x := contract hc (hsmall.trans hcb) (hw _ hx) h₁ h₃
  have hz : χ.G t x = 0 := by
    rw [h₄,← h₅]
    exact h₂
  obtain ⟨hs,hu⟩ := (q.graph hx').2.2.2.2.2.2.2.2.2
  rw [hz,mul_zero] at hs
  refine ⟨χ.Y t x,by linarith only [hs],fun y hy => ?_⟩
  have hy' : y ∈ B.d.closed := q.closed ▸ hy
  have hf : f y = χ.w t x y :=
    (hr ⟨y,hy'⟩).trans ((congrArg (fun z : X B => z ⟨y,hy'⟩) h₅).trans
      (q.wave_real hx' ⟨y,hy'⟩).symm)
  refine Eq.trans ?_ (hu hy).symm
  have hgg := congrFun (lift_diff U q.time g) y
  exact hgg.symm.trans (by change U _ _ + timeH H t * f y = _; rw [hf]; rfl)

end Corner.Inner
