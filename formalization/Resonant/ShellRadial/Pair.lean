module
public import Resonant.ShellRadial.Project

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

lemma shifted (ht : t ∈ spanR) : 1+t ∈ interiorR := by
  obtain ⟨h₁,h₂⟩ := ht
  exact ⟨by linarith,by linarith⟩

lemma unshift (N : ℕ) (f : Line) : radialInt N f = ∫ r in interiorR, r^(N-1) * f r := by
  let g : Line := fun r => r^(N-1)*f r
  rw [radialInt,← integral_indicator measurableSet_Ioo,← integral_indicator measurableSet_Ioo,
    ← integral_add_left_eq_self (interiorR.indicator g) 1]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : t ∈ spanR
  · rw [indicator_of_mem ht,indicator_of_mem (shifted ht)]
  have h : 1+t ∉ interiorR := by
    rintro ⟨h₁,h₂⟩
    exact ht ⟨by linarith,by linarith⟩
  rw [indicator_of_notMem ht,indicator_of_notMem h]

lemma lift_cont (hf : ContinuousOn f band) (hp : ContinuousOn p (sphere N)) :
    ContinuousOn (angularLift f p) (shell N).closed :=
  (hf.comp continuous_norm.continuousOn (fun _ hx => closed_bounds hx)).mul
    (Homogeneous.angle_cont hp)

lemma lift_pair (hN : 2 ≤ N) (hf : ContinuousOn f band) (hg : ContinuousOn g band)
    (hp : ContinuousOn p (sphere N)) (hq : ContinuousOn q (sphere N)) :
    Pairing (shell N) (angularLift f p) (angularLift g q) =
      radialInt N (f*g) * Angular.br p q := by
  apply separate hN ((lift_cont hf hp).mul (lift_cont hg hq)) (f*g) (p*q)
  intro y hy t ht
  have hr := inner_band (shifted ht)
  simp only [Pi.mul_apply,lift_scale hy hr]
  ring

lemma test_pair (hN : 2 ≤ N) (hf : ContinuousOn f band) (hp : ContinuousOn p (sphere N))
    (hc : ContinuousOn ψ (shell N).closed) :
    Pairing (shell N) (angularLift f p) ψ = radialInt N (f * coeff p ψ) := by
  let F : Field N := angularLift f p * ψ
  have hh : ContinuousOn F (shell N).closed := (lift_cont hf hp).mul hc
  have hi := ShellPolar.prod_int hN hh
  have := ShellPolar.finite hN
  change (∫ x in (shell N).Ω, F x) = _
  rw [ShellPolar.integral hN hh]
  refine (integral_integral_swap (f := fun y t => Tube.weighted (shell N) F (y,t)) hi).trans ?_
  rw [radialInt]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  simp only [Pi.mul_apply,coeff,Angular.br,avg,← integral_const_mul]
  apply setIntegral_congr_fun measurable
  intro y hy
  have hr := inner_band (shifted ht)
  simp only [Tube.weighted,jacobian hy,atR hy,F,Pi.mul_apply,lift_scale hy hr]
  ring


end Corner.ShellRadial
