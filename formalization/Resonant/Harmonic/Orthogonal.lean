module
public import Resonant.Harmonic.Green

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

open ShellPolar
lemma eigen_strict (hN : 2 ≤ N) : StrictMono (eigen N) := by
  intro i j hij
  have hi : (i:ℝ) < j := by exact_mod_cast hij
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  have h₁ : 0 < (j:ℝ) + i + N - 2 := by linarith [Nat.cast_nonneg (α := ℝ) i]
  unfold eigen
  nlinarith [mul_pos (sub_pos.mpr hi) h₁]

theorem Solid.orthogonal (hp : Solid l p) (hq : Solid m q) (hN : 2 ≤ N) (hl : l ≠ m) :
    avg (p*q) = 0 := by
  let f := fun x => Lap (angle p) x * angle q x - Lap (angle q) x * angle p x
  have h₁ := hp.classical hN
  have h₂ := hq.classical hN
  have hc : ContinuousOn f (shell N).closed :=
    ((Physical.lap_cont h₁.1).mul (Nonlinear.classical_cont h₂)).sub
      ((Physical.lap_cont h₂.1).mul (Nonlinear.classical_cont h₁))
  have he : (∫ x in (shell N).Ω, f x) =
      radialInt N (fun r => 1/r^2) * avg ((eigen N m - eigen N l) • (p*q)) := by
    apply separate hN hc
    rintro y hy t ⟨ht,_⟩
    have ht' : 0 < 1+t := by linarith
    have hne := smul_ne_zero ht'.ne' (Shell.unit_ne hy)
    dsimp only [f]
    rw [hp.angle_lap hne,hq.angle_lap hne,norm_smul,Real.norm_of_nonneg ht'.le,
      unit_iff.mp hy,mul_one,angle_radial hy ht',angle_radial hy ht',
      Pi.smul_apply,Pi.mul_apply,smul_eq_mul]
    ring
  have hz : radialInt N (fun r => 1/r^2) * ((eigen N m - eigen N l) * avg (p*q)) = 0 := by
    rw [avg,← integral_const_mul]
    exact he.symm.trans (symmetric (geometry hN) h₁ h₂)
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (norm_weight N).ne')).resolve_left
    (sub_ne_zero.mpr ((eigen_strict hN).injective.ne hl.symm))

end Corner.Harmonic
