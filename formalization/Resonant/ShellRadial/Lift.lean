module
public import Resonant.ShellRadial.Interval

@[expose] public noncomputable section
namespace Corner.ShellRadial
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {N l k n : ℕ} {v : Normal} {d e : Data N} {x y z : E N} {p q : Field N}
  {U R V : Family N} {a b c h r s t L A I : ℝ} {χ : Line} {H : ℕ → ℝ}
open Harmonic ShellPolar
variable {w : E N} {m i j : ℕ} {F G : Field N}

open Shell Physical
variable {f g u V₀ W₀ : Line} {ψ Y : Field N} {μ ν : ℝ}

def op (N : ℕ) (h L : ℝ) (V f : Line) (r : ℝ) :=
  -h^2 * (deriv (deriv f) r + ((N:ℝ)-1)/r * deriv f r) + (L/r^2 + V r)*f r

def radialPotential (F : Field N) (h : ℝ) (V : Line) :=
  ∀ x ∈ (shell N).closed, 2 * F x / h = V ‖x‖

lemma Profile.classical (hf : Profile f) (hp : Solid l p) (hN : 2 ≤ N) :
    ClassicalField (shell N) (angularLift f p) := by
  have hb : ∀ x ∈ (shell N).closed, ContDiffAt ℝ 2 (f ∘ radius) x :=
    fun x hx => (hf.reg _ (closed_bounds hx)).comp x (contDiffAt_id.norm ℝ (closed_ne hx))
  have ht := hp.classical hN
  refine ⟨fun x hx => (hb x hx).mul (ht.1 x hx),?_⟩
  intro x hx e he
  have hv : deriv f ‖x‖ = 0 := by
    rcases boundary hx with h|h
    · rw [h,hf.left]
    · rw [h,hf.right]
  have hg := (hb x hx.1).differentiableAt (by decide)
  have hh := (ht.1 x hx.1).differentiableAt (by decide)
  change fderiv ℝ ((f ∘ radius) * angle p) x e = 0
  rw [(hg.hasFDerivAt.mul hh.hasFDerivAt).fderiv]
  simp only [add_apply,smul_apply,smul_eq_mul,
    chain_d ((hf.reg _ (closed_bounds hx.1)).differentiableAt (by decide))
      (differentiableAt_fun_id.norm ℝ (closed_ne hx.1)),ht.2 x hx e he,hv]
  ring

lemma lift_lap (hf : ContDiffAt ℝ 2 f ‖x‖) (hp : Solid l p) (hx : x ≠ 0) :
    Lap (angularLift f p) x =
      (deriv (deriv f) ‖x‖ + ((N:ℝ)-1)/‖x‖*deriv f ‖x‖ -
       eigen N l/‖x‖^2 * f ‖x‖) * angle p x := by
  have hm : ContDiffAt ℝ 2 radius x := contDiffAt_id.norm ℝ hx
  have hl : Lap radius x = ((N:ℝ)-1)/‖x‖ :=
    (eq_div_iff (norm_ne_zero_iff.mpr hx)).mpr ((mul_comm _ _).trans (norm_lap hx))
  change Lap (fun x => (f ∘ radius) x * angle p x) x = _
  rw [product_lap (hf.comp x hm) ((hp.angle_smooth hx).of_le (by simp)),
    chain_lap hf hm,chain_grad (hf.differentiableAt (by decide)) (hm.differentiableAt (by decide)),
    norm_grad hx,unit_iff.mp (direction_mem hx),hl,hp.angle_lap hx,map_smul,direction,map_smul,
    hp.radial_derivative hx,smul_zero,smul_zero]
  simp only [Function.comp_apply]
  ring

lemma action (hh : 0 < h) (hV : radialPotential F h V₀) (hf : Profile f)
    (hp : Solid l p) (hx : x ∈ (shell N).closed) :
    P (shell N) h F (angularLift f p) x =
      angularLift (op N h (h^2 * eigen N l) V₀ f) p x := by
  rw [P,Lin,lift_lap (hf.reg _ (closed_bounds hx)) hp (closed_ne hx)]
  change (-(h^3) * _ + 2 * (F x - 0) * (f ‖x‖ * angle p x)) / h = op _ _ _ _ _ _ * angle p x
  rw [op,← hV x hx]
  field_simp
  ring


end Corner.ShellRadial
