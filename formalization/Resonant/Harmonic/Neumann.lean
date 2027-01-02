module
public import Resonant.Harmonic.Angle
public import Resonant.Reference.Defining
public import Resonant.Physical.Green

@[expose] public noncomputable section
namespace Corner.Harmonic
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {N l k n : ℕ} {v : Normal} {d e : Data N} {x y z : E N} {p q : Field N}
  {U R V : Family N} {a b c h r s t L A I : ℝ} {χ : Line} {H : ℕ → ℝ}
open Shell
variable {g : E N ≃ₗᵢ[ℝ] E N} {u f : Field N} {B θ : ℝ} {M : ℕ}
open Physical Outside
variable {i j : Fin N} {F : E N →ₗ[ℝ] E N}
open Flatten
variable {m j₀ : ℕ} {w v₀ e₀ : E N} {F₀ G₀ : Field N}

lemma outer_normal (hx : x ∈ frontier (shell N).Ω) (he : ‖x‖ = 3/2) :
    Outward (shell N).Ω x (direction x) := by
  have hn := closed_ne hx.1
  have hh := ShellPolar.gradient hn
  have hu := unit_iff.mp (direction_mem hn)
  have ht : _root_.gradient ((shell N).q - fun _ => 1/2) x = direction x := by
    rw [← hh]
    apply (InnerProductSpace.toDual ℝ (E N)).injective
    rw [toDual_gradient,toDual_gradient]
    exact fderiv_sub_const _
  refine ⟨(shell N).q - fun _ => 1/2,?_,?_,?_,?_,?_⟩
  · exact ((contDiffAt_id.norm ℝ hn).sub contDiffAt_const).sub contDiffAt_const
  · change ‖x‖-1-1/2 = 0
    linarith
  · rw [ht]
    exact Shell.unit_ne (direction_mem hn)
  · filter_upwards [(continuous_norm.continuousAt (x := x)).eventually (lt_mem_nhds
      (show 1/2 < ‖x‖ by linarith))] with y hy
    change (1/2 < ‖y‖ ∧ ‖y‖ < 3/2) ↔ ‖y‖-1-1/2 < 0
    simp only [and_iff_right hy]
    constructor <;> intro h <;> linarith
  rw [ht,hu,inv_one,one_smul]

lemma inner_normal (hx : x ∈ frontier (shell N).Ω) (he : ‖x‖ = 1/2) :
    Outward (shell N).Ω x (-direction x) := by
  have hn := closed_ne hx.1
  have ht : _root_.gradient (fun y : E N => -(‖y‖-1/2)) x = -direction x := by
    apply (InnerProductSpace.toDual ℝ (E N)).injective
    rw [toDual_gradient,map_neg,fderiv_fun_neg,direction,← gradient_radial hn (1/2),toDual_gradient]
  refine ⟨fun y : E N => -(‖y‖-1/2),((contDiffAt_id.norm ℝ hn).sub contDiffAt_const).neg,
    by simp [he],by rw [ht]; exact neg_ne_zero.mpr (Shell.unit_ne (direction_mem hn)),?_,?_⟩
  · filter_upwards [(continuous_norm.continuousAt (x := x)).eventually (gt_mem_nhds
      (show ‖x‖ < 3/2 by linarith))] with y hy
    change (1/2 < ‖y‖ ∧ ‖y‖ < 3/2) ↔ -(‖y‖-1/2) < 0
    simp only [and_iff_left hy,neg_lt_zero,sub_pos]
  rw [ht,norm_neg,unit_iff.mp (direction_mem hn),inv_one,one_smul]

lemma Solid.classical (hp : Solid l p) (hN : 2 ≤ N) : ClassicalField (shell N) (angle p) := by
  refine ⟨fun x hx => (hp.angle_smooth (closed_ne hx)).of_le (by simp),?_⟩
  intro x hx w hw
  have he : fderiv ℝ (angle p) x (direction x) = 0 := by
    rw [direction,map_smul,hp.radial_derivative (closed_ne hx.1),smul_zero]
  have hn := RefBuild.inward_eq (geometry hN) hx hw
  rcases boundary hx with h|h
  · have hm := neg_injective (hn.symm.trans (RefBuild.inward_eq (geometry hN) hx (inner_normal hx h)))
    rw [hm,map_neg,he,neg_zero]
  exact (neg_injective (hn.symm.trans (RefBuild.inward_eq (geometry hN) hx
    (outer_normal hx h)))).symm ▸ he

end Corner.Harmonic
