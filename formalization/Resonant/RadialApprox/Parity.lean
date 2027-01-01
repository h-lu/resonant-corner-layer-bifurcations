module
public import Resonant.RadialApprox.Equation
public import Resonant.Moments.Polynomial

@[expose] public noncomputable section
namespace Corner.RadialApprox
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {N l k n : ℕ} {v : Normal} {d e : Data N} {x y z : E N} {p q : Field N}
  {U R V : Family N} {a b c h r s t L I : ℝ} {χ : Line} {H : ℕ → ℝ}
open Shell
variable {g : E N ≃ₗᵢ[ℝ] E N} {u f : Field N} {B₀ θ : ℝ} {M : ℕ}

open RefBuild NormalODE Outside
variable {O S K : Set (E N)} {Y : E N → Line} {ρ γ δ : Field N} {i j : ℕ}
  {W F : Coeff N} {T : Collar d} {P : Layout d}
variable {C : Collar ((shell N).mean p)} {B : Layout ((shell N).mean p)}
open ShellInvariant
variable {D : Built v (0 : Field N) R} {η ψ ϕ : Line} {M₀ : ℝ}

def firstLine (D : Built v (0 : Field N) R) := D.W 1 (pole N)

lemma pole_region (hN : 2 ≤ N) (C : Collar ((shell N).mean p)) : pole N ∈ region C := by
  have hm : pole N ∈ ((shell N).mean p).surface := by
    rw [zero_set]
    exact Harmonic.pole_mem (by omega)
  rw [region,mem_ofPred_eq,infDist_zero_of_mem hm]
  exact lt_trans (show (0:ℝ) < (1/5) by norm_num) C.radius

lemma line_smooth (hN : 2 ≤ N) (D : Built v (0 : Field N) R) :
    ContDiff ℝ ∞ (firstLine D) := (D.inner.bound 1).reg.slice (pole_region hN D.B.T)

lemma line_growth (hN : 2 ≤ N) (D : Built v (0 : Field N) R) :
    PolynomialGrowth (firstLine D) := (D.inner.bound 1).bound.growth (pole_region hN D.B.T)

lemma line_eq (hN : 2 ≤ N) (D : Built v (0 : Field N) R) (s : ℝ) :
    A v.lower (firstLine D) s = ((N:ℝ)-1) * deriv v.lower s := by
  rw [firstLine,first_zero hN D (pole_region hN D.B.T),unit_iff.mp
    (Harmonic.pole_mem (N := N) (by omega)),div_one]

lemma deriv_odd (he : Function.Even ϕ) (s : ℝ) : deriv ϕ (-s) = -deriv ϕ s := by
  have hh : deriv (fun t => ϕ (-t)) s = deriv ϕ s := by rw [show (fun t => ϕ (-t)) = ϕ from funext he]
  rw [deriv_comp_neg] at hh
  exact neg_eq_iff_eq_neg.mp hh

lemma line_odd (hN : 2 ≤ N) (hv : Calibrated v) (D : Built v (0 : Field N) R) :
    Function.Odd (firstLine D) := by
  have hs := line_smooth hN D
  have hp := line_growth hN D
  have he : (fun t => firstLine D (-t)) = fun t => (-1:ℝ) * firstLine D t := by
    refine unshifted_unique hv.lower hv.no_zero (f := fun t => ((N:ℝ)-1)*deriv v.lower (-t))
      ((hs.comp contDiff_id.neg).of_le (by simp)) hp.reflect (fun s => ?_)
      ((contDiff_const.mul hs).of_le (by simp)) (hp.constant_mul _) fun s => ?_
    · rw [A_reflect hv.lower.even,line_eq hN]
    rw [A_coeff,line_eq hN,deriv_odd hv.lower.even]
    ring
  intro s
  simpa using congrFun he s

lemma first_factor (hN : 2 ≤ N) (hv : Calibrated v) (D : Built v (0 : Field N) R)
    (hx : x ∈ region D.B.T) : D.W 1 x = fun s => ‖x‖⁻¹ * firstLine D s := by
  have hb := D.inner.bound 1
  refine unshifted_unique hv.lower hv.no_zero (f := fun s => ((N:ℝ)-1)/‖x‖ * deriv v.lower s)
    ((hb.reg.slice hx).of_le (by simp)) (hb.bound.growth hx) (first_zero hN D hx)
    ((contDiff_const.mul (line_smooth hN D)).of_le (by simp))
    ((line_growth hN D).constant_mul _) fun s => ?_
  rw [A_coeff,line_eq hN]
  ring

end Corner.RadialApprox
