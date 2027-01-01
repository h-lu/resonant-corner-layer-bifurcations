module
public import Resonant.ShellMoment.Test

@[expose] public noncomputable section
namespace Corner.ShellMoment
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {N n k l : ℕ} {v : Normal} {d : Data N} {R U : Family N}
  {a b c s r t h C M B : ℝ} {x : E N} {ψ f g : Field N}
open Counting

def amp (k : ℕ) (s : ℝ) := (1+s^2)^k
def stretch (d : Data N) (h : ℝ) (x : E N) := d.q x / h
def probe (d : Data N) (h : ℝ) (k : ℕ) := amp k ∘ stretch d h

lemma amp_reg (k : ℕ) : ContDiff ℝ ∞ (amp k) :=
  (contDiff_const.add (contDiff_id.pow 2)).pow k

lemma amp_pos (k : ℕ) (s : ℝ) : 0 < amp k s := by unfold amp; positivity

lemma amp_bound (k : ℕ) (s : ℝ) : |deriv (amp k) s| ≤ (k:ℝ) * amp k s := by
  cases k with
  | zero =>
    rw [show amp 0 = fun _ => 1 by ext; simp [amp],deriv_const]
    simp
  | succ k =>
    have h := ((((hasDerivAt_id' s).pow 2).const_add (1:ℝ)).pow (k+1)).deriv
    change deriv (fun s : ℝ => (1+s^2)^(k+1)) s = ((k+1:ℕ):ℝ) * (1+s^2)^(k+1-1) * (((2:ℕ):ℝ)*s^(2-1:ℕ)*1) at h
    unfold amp
    rw [h,Nat.add_sub_cancel,Nat.cast_ofNat,show 2-1 = (1:ℕ) from rfl,pow_one,mul_one,
      abs_mul,abs_of_nonneg (by positivity : 0 ≤ ((k+1:ℕ):ℝ)*(1+s^2)^k),abs_mul,
      abs_of_pos (by norm_num : (0:ℝ)<2),pow_succ (1+s^2) k,← mul_assoc ((k+1:ℕ):ℝ) ((1+s^2)^k)]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (|s|-1),_root_.sq_abs s]) (by positivity)

lemma probe_reg (hd : Geometry d) (h : ℝ) (k : ℕ) : Smooth d.closed (probe d h k) :=
  fun x hx => (amp_reg k).contDiffAt.comp x ((hd.gap_smooth x hx).div_const h)

lemma gradient_norm (hd : Geometry d) (hh : 0 < h) (hx : x ∈ d.closed) (k : ℕ) :
    h * ‖gradient (probe d h k) x‖ =
      |deriv (amp k) (stretch d h x)| * ‖gradient d.q x‖ := by
  have hq := (hd.gap_smooth x hx).differentiableAt (by simp)
  have hf : DifferentiableAt ℝ (stretch d h) x :=
    ((hasDerivAt_id' (d.q x)).div_const h).differentiableAt.comp x hq
  have he : gradient (stretch d h) x = (1/h) • gradient d.q x := by
    have h₁ := (hasDerivAt_id' (d.q x)).div_const h
    exact (ShellRadial.chain_grad h₁.differentiableAt hq).trans (by rw [h₁.deriv])
  rw [probe,ShellRadial.chain_grad ((amp_reg k).differentiable (by simp) _) hf,he,
    norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 1/h)]
  field_simp

lemma gap_grad (hd : Geometry d) :
    ∃ B > 0, ∀ x ∈ d.closed, ‖gradient d.q x‖ ≤ B := by
  have hc := Physical.grad_cont (d := d) (u := d.q) fun x hx =>
    (hd.gap_smooth x hx).of_le (by simp)
  obtain ⟨B,hB⟩ := hd.compact.exists_bound_of_continuousOn hc
  exact ⟨|B|+1,by positivity,fun x hx => (hB x hx).trans (by linarith [le_abs_self B])⟩

lemma power_grad (hd : Geometry d) (hh : 0 < h) (hx : x ∈ d.closed)
    (hb : ‖gradient d.q x‖ ≤ B) (k : ℕ) :
    h^2 * ‖gradient (probe d h k) x‖^2 ≤ ((k:ℝ)*B)^2 * (probe d h k x)^2 := by
  rw [← mul_pow,← mul_pow,gradient_norm hd hh hx]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [mul_right_comm (k:ℝ) B]
  exact mul_le_mul (amp_bound _ _) hb (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg k)
    (amp_pos _ _).le)

end Corner.ShellMoment
