module
public import Resonant.ShellPolar.Separate
public import Resonant.Zoom.Boot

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

structure Solid (l : ℕ) (p : Field N) : Prop where
  reg : ContDiff ℝ ∞ p
  lap : ∀ x, Lap p x = 0
  scale : ∀ t : ℝ, ∀ x, p (t • x) = t^l * p x

lemma homogeneous_euler (h : ∀ t : ℝ, ∀ x, p (t • x) = t^l * p x)
    (hx : DifferentiableAt ℝ p x) : fderiv ℝ p x x = (l:ℝ)*p x := by
  have hf : HasDerivAt (fun t : ℝ => p (t • x)) (fderiv ℝ p x x) 1 := by
    have ht : HasDerivAt (fun t : ℝ => t • x) x 1 := by
      simpa using (hasDerivAt_id' (1:ℝ)).smul_const x
    exact (show HasFDerivAt p (fderiv ℝ p x) ((1:ℝ) • x) by simpa using hx.hasFDerivAt).comp_hasDerivAt 1 ht
  have hg : HasDerivAt (fun t : ℝ => t^l * p x) (l * p x) 1 := by
    simpa using ((hasDerivAt_id' (1:ℝ)).pow l).mul_const (p x)
  rw [show (fun t : ℝ => p (t • x)) = (fun t : ℝ => t^l * p x) from funext fun t => h t x] at hf
  exact hf.unique hg

namespace Solid
lemma cst (c : ℝ) : Solid 0 (fun _ : E N => c) :=
  ⟨contDiff_const,fun _ => by rw [Lap,InnerProductSpace.laplacian_const,Pi.zero_apply],
    fun _ _ => by simp⟩

lemma zero (l : ℕ) : Solid l (0 : Field N) :=
  ⟨contDiff_const,fun x => (cst 0).lap x,fun _ _ => by simp⟩

lemma add (hp : Solid l p) (hq : Solid l q) : Solid l (p+q) := by
  refine ⟨hp.reg.add hq.reg,fun x => ?_,fun t x => by simp [hp.scale,hq.scale,mul_add]⟩
  have h₁ : ContDiffAt ℝ 2 p x := hp.reg.contDiffAt.of_le (by simp)
  have h₂ : ContDiffAt ℝ 2 q x := hq.reg.contDiffAt.of_le (by simp)
  exact (h₁.laplacian_add h₂).trans (by change Lap p x + Lap q x = _; rw [hp.lap,hq.lap,add_zero])

lemma smul (hp : Solid l p) (a : ℝ) : Solid l (a • p) := by
  refine ⟨contDiff_const.smul hp.reg,fun x => ?_,fun t x => by
    simp [hp.scale,mul_left_comm]⟩
  have h₁ : ContDiffAt ℝ 2 p x := hp.reg.contDiffAt.of_le (by simp)
  exact (InnerProductSpace.laplacian_smul a h₁).trans (by
    change a • Lap p x = _; rw [hp.lap,smul_zero])

lemma sub (hp : Solid l p) (hq : Solid l q) : Solid l (p-q) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using hp.add (hq.smul (-1))

lemma euler (hp : Solid l p) (x : E N) : fderiv ℝ p x x = (l:ℝ)*p x :=
  homogeneous_euler hp.scale (hp.reg.differentiable (by simp) _)

lemma constant (hp : Solid 0 p) : p x = p y := by
  have h (z : E N) : p 0 = p z := by simpa using hp.scale 0 z
  exact (h x).symm.trans (h y)

end Solid

end Corner.Harmonic
