module
public import Resonant.Flux.Split

@[expose] public noncomputable section
namespace Corner.Flux
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {M : Cylinder} {v : Normal} {L : Levels}
  {u w f g : Wave} {y y' : H} {r s : graph S.A} {a h t b c C : ℝ}
  {i j : Axis} {p : Plane} {z x : ℝ} {G : Axis → Wave} {α β : ℂ}


def Major (f : Wave) (a : ℝ) := ∀ z x : ℝ, (1+|z|)^2 * ‖f z x‖ ≤ a

def baseSize := ‖rep Orbit.envelope‖ + 1

lemma base_pos : 0 < baseSize := by unfold baseSize; positivity

lemma Major.pos (hf : Major f a) : 0 ≤ a :=
  (mul_nonneg (sq_nonneg _) (norm_nonneg _)).trans (hf 0 0)

lemma Major.bound (hf : Major f a) (hy : Rep y f) : ‖y‖ ≤ a * baseSize := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hf.pos)
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hy,read Orbit.envelope_mem] with p hp he
  rw [hp,he]
  change ‖f p.1 p.2‖ ≤ a * ‖(((1+p.1^2)⁻¹:ℝ):ℂ)‖
  rw [Complex.norm_real,Real.norm_of_nonneg (by positivity),← div_eq_mul_inv,le_div_iff₀' (by positivity)]
  exact (mul_le_mul_of_nonneg_right
    (show 1+p.1^2 ≤ (1+|p.1|)^2 by nlinarith [sq_abs p.1,abs_nonneg p.1])
    (norm_nonneg _)).trans (hf _ _)

lemma j_bound (M : Cylinder) (h : ℝ) (s : graph S.A) :
    ‖J S.A s‖ ≤ Real.sqrt (Rungs.weight M h s) := by
  apply Real.le_sqrt_of_sq_le
  rw [Rungs.weight_eq]
  linarith only [sq_nonneg ‖Meridian.Z S.A s‖,sq_nonneg (h*M.ρ*‖X S.A s‖),
    sq_nonneg ‖Meridian.B S.A s‖]

lemma eval_bound (hm : ModelSmooth M) (hh : 0 < h) (s : graph S.A) {Y : Axis → H}
    (hy : ∀ i, ‖Y i‖ ≤ a) :
    ‖evaluate h s Y‖ ≤ 3 * a * Rungs.constant M * Real.sqrt (Rungs.weight M h s) := by
  have ha := (norm_nonneg _).trans (hy 0)
  have hb (i : Axis) :
      ‖(FlatForm.wt h i:ℂ)*⟪slot S i s,Y i⟫_ℂ‖ ≤
        a * Rungs.constant M * Real.sqrt (Rungs.weight M h s) := by
    have hi := Shear.wt_pos hh i
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hi.le]
    refine (mul_le_mul_of_nonneg_left ((norm_inner_le_norm ..).trans
      (mul_le_mul_of_nonneg_left (hy i) (norm_nonneg _))) hi.le).trans ?_
    rw [← mul_assoc,mul_comm _ a,mul_assoc a]
    exact mul_le_mul_of_nonneg_left (Rungs.slot_size hm h s i) ha
  refine ((norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => hb i)).trans_eq ?_
  simp [Axis]
  ring


end Corner.Flux
