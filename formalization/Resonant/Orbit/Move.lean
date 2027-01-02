module
public import Resonant.Orbit.Phase

@[expose] public noncomputable section
namespace Corner.Orbit
open Set Filter Topology MeasureTheory
open scoped ContDiff Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {f g w u : Wave} {U V W : WaveJet} {M : Cylinder} {v : Normal}
  {a b c h z x t ε : ℝ} {s : ℂ} {i j k m n : ℕ} {p q : ℝ × ℝ}
open Meridian
variable {S : Scale} {y y₁ : H} {v₀ v₁ : graph S.A}
variable {r r₀ r₁ : Param}


def shift (p : Plane) (f : Wave) : Wave := fun z x => f (z+p.1) (x+p.2)
def move (r : Param) (f : Wave) := oscillate r.2 * shift r.1 f

lemma shift_rapid (hf : rapidWave f) (p : Plane) : rapidWave (shift p f) := by
  refine ⟨hf.1.comp (contDiff_id.add contDiff_const),fun z x => ?_,fun i j => ?_⟩
  · rw [shift,add_right_comm]
    exact hf.2.1 _ _
  · obtain ⟨C,hC,hb⟩ := hf.2.2 i j
    refine ⟨(1+|p.1|)^j*C,by positivity,fun z x => ?_⟩
    have h₀ : 1+|z| ≤ (1+|p.1|)*(1+|z+p.1|) := by
      have hh := abs_sub (z+p.1) p.1
      rw [add_sub_cancel_right] at hh
      linarith [mul_nonneg (abs_nonneg p.1) (abs_nonneg (z+p.1))]
    change _ * ‖iteratedFDeriv ℝ i (fun q => Function.uncurry f (q+p)) (z,x)‖ ≤ _
    rw [iteratedFDeriv_comp_add_right]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₀ j)
      (norm_nonneg _)).trans ?_
    rw [mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb _ _) (by positivity)

lemma move_rapid (hf : rapidWave f) (r : Param) : rapidWave (move r f) :=
  modulate_rapid (shift_rapid hf _) _

lemma move_apply (r : Param) (f : Wave) (z x : ℝ) :
    move r f z x = phase (r.2*z)*f (z+r.1.1) (x+r.1.2) := rfl

lemma move_zero (f : Wave) : move 0 f = f := by
  funext z x
  simp [move_apply,phase_zero]

lemma move_add (r : Param) (f g : Wave) : move r (f+g) = move r f + move r g := by
  funext z x
  simp only [move_apply,Pi.add_apply,mul_add]

lemma move_smul (r : Param) (s : ℂ) (f : Wave) : move r (s • f) = s • move r f := by
  funext z x
  simp only [move_apply,Pi.smul_apply,smul_eq_mul,mul_left_comm]

lemma move_move (r q : Param) (f : Wave) :
    move r (move q f) = phase (q.2*r.1.1) • move (r+q) f := by
  funext z x
  simp only [move_apply,Prod.fst_add,Prod.snd_add,Pi.smul_apply,smul_eq_mul,mul_add,add_mul,
    phase_add,add_assoc]
  ring

lemma onto (r : Param) (hf : rapidWave f) : ∃ g, rapidWave g ∧ move r g = f := by
  let c := phase ((-r).2*r.1.1)
  have hc : c ≠ 0 := norm_ne_zero_iff.mp (by rw [show ‖c‖ = 1 from phase_norm _]; norm_num)
  refine ⟨_,smul_rapid (move_rapid hf (-r)) c⁻¹,?_⟩
  rw [move_smul,move_move,add_neg_cancel,move_zero,inv_smul_smul₀ hc]


end Corner.Orbit
