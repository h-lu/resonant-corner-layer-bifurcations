module
public import Resonant.Outside.Maximum
public import Resonant.Physical.Form
public import TauCeti.Analysis.Sobolev.W1p.ChainRule

/-! A coercive Neumann form and comparison against arbitrary
nonnegative Sobolev tests. -/
@[expose] public noncomputable section
namespace Corner.Outside
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti Physical
open scoped ContDiff RealInnerProductSpace ENNReal NNReal
set_option autoImplicit false
variable {N : ℕ} {d : Data N} {hd : Geometry d} {h : ℝ} {u v : Field N}
variable {z w : Space hd} {F : Field N}
set_option maxHeartbeats 900000

structure Operator (hd : Geometry d) where
  k : ℝ
  V : Field N
  δ : ℝ
  kp : 0 < k
  dp : 0 < δ
  cont : ContinuousOn V d.closed
  gap : ∀ x ∈ d.closed, δ ≤ V x

def cut {a : ℝ} (ha : 0 ≤ a) (z : Space hd) : Space hd :=
  W1p.posPartAbove (by norm_num) ha z

lemma cut_value {a : ℝ} (ha : 0 ≤ a) (z : Space hd) :
    ⇑(J hd (cut ha z)) =ᵐ[volume.restrict d.Ω] fun x => max (J hd z x - a) 0 := by
  rw [J_val,J_val]; exact W1p.value_posPartAbove_ae _ _ _

lemma cut_grad {a : ℝ} (ha : 0 ≤ a) (z : Space hd) :
    ⟪G hd z,G hd (cut ha z)⟫ = ⟪G hd (cut ha z),G hd (cut ha z)⟫ := by
  rw [L2.inner_def,L2.inner_def,G_val,G_val]
  apply integral_congr_ae
  filter_upwards [W1p.gradient_posPartAbove_ae (by norm_num) ha z] with x hx
  rw [cut,hx,Set.indicator]
  split <;> simp

namespace Operator
variable (A : Operator hd)

def form : Space hd →L[ℝ] Space hd →L[ℝ] ℝ :=
  formAdd A.k 1 (dotPair.bilinearComp (G hd) (G hd))
    (dotPair.bilinearComp ((mult hd A.cont).comp (J hd)) (J hd))

lemma eval (z w : Space hd) : A.form z w = A.k*⟪G hd z,G hd w⟫ +
    ∫ x in d.Ω, A.V x * J hd z x * J hd w x := by
  have hv : A.form z w = A.k*⟪G hd z,G hd w⟫ +
      ⟪mult hd A.cont (J hd z),J hd w⟫ := by
    conv_rhs => rhs; rw [← one_mul ⟪_,_⟫]
    rfl
  rw [hv,inner_ae (mult_ae hd A.cont (v := J hd z) EventuallyEq.rfl)
    (U := _) (W := J hd w) EventuallyEq.rfl]
  rfl

lemma int (z w : Space hd) : Integrable (fun x => A.V x * J hd z x * J hd w x)
    (volume.restrict d.Ω) :=
  (show MemLp (fun x => A.V x * J hd z x) 2 (volume.restrict d.Ω) from
    (boundedLp hd A.cont).mul (Lp.memLp _)).integrable_mul (Lp.memLp _)

lemma sym (z w : Space hd) : A.form z w = A.form w z := by
  rw [A.eval,A.eval,real_inner_comm (G hd z)]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun _ => by ring)

lemma lower (z : Space hd) :
    A.δ*‖J hd z‖^2 + A.k*‖G hd z‖^2 ≤ A.form z z := by
  have hm := Lp.memLp (J hd z)
  rw [A.eval,real_inner_self_eq_norm_sq,add_comm,add_le_add_iff_left,
    ← real_inner_self_eq_norm_sq,inner_ae (U := J hd z) (W := J hd z)
      EventuallyEq.rfl EventuallyEq.rfl,Pairing,← integral_const_mul]
  refine integral_mono_ae ((hm.integrable_mul hm).const_mul _) (A.int z z) ?_
  filter_upwards [ae_restrict_mem hd.isOpen.measurableSet] with x hx
  change A.δ * (J hd z x * J hd z x) ≤ _
  rw [mul_assoc (A.V x)]
  exact mul_le_mul_of_nonneg_right (A.gap x (subset_closure hx)) (mul_self_nonneg _)

def energy : Energy (Space hd) where
  Q := A.form
  sym := A.sym
  lower := by
    refine ⟨min A.δ A.k,lt_min A.dp A.kp,fun z => ?_⟩
    rw [norm_sq, mul_add]
    exact (add_le_add (mul_le_mul_of_nonneg_right (min_le_left ..) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (min_le_right ..) (sq_nonneg _))).trans (A.lower z)

lemma coercive : IsCoercive A.form := by
  obtain ⟨c,hc,h⟩ := A.energy.lower
  exact ⟨c,hc,fun z => by rw [mul_assoc,← sq]; exact h z⟩

lemma value_lower (z : Space hd) : A.δ*‖J hd z‖^2 ≤ A.form z z :=
  (le_add_of_nonneg_right (mul_nonneg A.kp.le (sq_nonneg _))).trans (A.lower z)

lemma cut_le {a : ℝ} (ha : 0 ≤ a) (z : Space hd) :
    A.form (cut ha z) (cut ha z) ≤ A.form z (cut ha z) := by
  rw [A.eval,A.eval,cut_grad ha,add_le_add_iff_left]
  refine integral_mono_ae (A.int ..) (A.int ..) ?_
  filter_upwards [ae_restrict_mem hd.isOpen.measurableSet,cut_value ha z] with x hx hx'
  rw [hx']
  have h₀ := A.dp.le.trans (A.gap x (subset_closure hx))
  rcases le_total (J hd z x - a) 0 with h | h
  · rw [max_eq_right h]; simp
  · rw [max_eq_left h]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_le_self _ ha) h₀) h

lemma nonpos (h : ∀ w : Space hd, (∀ᵐ x ∂volume.restrict d.Ω, 0 ≤ J hd w x) → A.form z w ≤ 0) :
    ∀ᵐ x ∂volume.restrict d.Ω, J hd z x ≤ 0 := by
  let w := cut (le_refl (0:ℝ)) z
  have hv : ⇑(J hd w) =ᵐ[volume.restrict d.Ω] fun x => max (J hd z x) 0 := by
    simpa [w] using cut_value (le_refl (0:ℝ)) z
  have hn : A.form z w ≤ 0 := h w (hv.mono fun x hx => hx.symm ▸ le_max_right _ _)
  have he : w = 0 := by
    by_contra hne
    exact (A.energy.pos hne).not_ge ((A.cut_le le_rfl z).trans hn)
  rw [he,map_zero] at hv
  filter_upwards [hv,Lp.coeFn_zero ℝ 2 (volume.restrict d.Ω)] with x hx hz
  exact (le_max_left ..).trans_eq (hx.symm.trans hz)

end Operator
end Corner.Outside
