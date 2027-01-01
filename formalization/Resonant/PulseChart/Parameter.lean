module
public import Resonant.PulseChart.Inputs

@[expose] public noncomputable section
namespace Corner.PulseChart
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce RankOne Directional Control
variable {N : ℕ} {d : Data N} {D K : Set (E N)} {v : Normal} {U V V₀ : Family N}
  {x y z : E N} {ψ f g φ : Field N} {χ η w : Line} {a b c r s t C ε : ℝ}
  {H l : ℕ → ℝ} {Ψ : ℕ → Field N} {L γ ρ d₀ J₂ : ℝ}
  {p : Pulses N} {i k n j : ℕ} {m : ℤ}
  {W Y B₀ : Coeff N} {F G Z₀ : E N → Line} 
  {A₀ W₀ : Past N} {Y₀ : Set (Field N)} {p₀ T₀ pwr : ℝ}
  {Ξ : ℕ → Controls → ScalarChart N} {u : Field N} {r₀ r₁ : Controls}
  {B : Base N} {u₀ v₀ w₀ a₀ b₀ z₀ : X B} {Φ : RealChart N}
  {T : Outside.Collar B.d} {M : Annulus.Frame B.d D ρ}
open Isolate Corner.Complement
variable {Z₁ V₁ : ℝ → X B} {μ : Line} {f₀ g₀ : X B}
variable {κ β θ q P Q : ℝ} {hh : Down p.H}
open Corner.Separation
open Pulse
variable {r₂ r₃ : Controls} {Ξ' : ℕ → Controls → ScalarChart N}

namespace Inputs
variable (h : Inputs B p A₀ Ξ i T₀ t)
include h

lemma mass : ContinuousOn (fun r => Minimum.mass B Ξ i r t) cubeSet :=
  (moment_smooth B).continuous.comp_continuousOn h.vector

lemma positive (r : Controls) (hr : Box r) : 0 < Minimum.mass B Ξ i r t :=
  (h.slice r hr).positive

lemma param (κ : ℝ) :
    ContinuousOn (fun r => Minimum.param B p A₀ Ξ κ i r t) cubeSet := by
  let δ := p.H i^κ
  have hp : 0 < δ := Real.rpow_pos_of_pos (h.slice _ Pulse.zero).pos _
  have hc : ContinuousOn (fun _ : Controls => δ) cubeSet := continuousOn_const
  have hl := (pair B).continuous.comp_continuousOn h.vector
  have h₁ := (hc.prodMk (hc.mul h.mass)).prodMk
    (((hc.smul h.inverse).prodMk (hc.smul h.vector)).prodMk
      ((hc.div h.mass (fun _ hr => (h.positive _ hr).ne')).smul hl))
  have h₂ := ((continuousOn_const (c := -(δ^7)⁻¹)).smul (h.inverse.clm_apply h.error)).prodMk
    ((hl.clm_apply h.error).div (h.mass.mul (hc.pow 10))
      (fun r hr => mul_ne_zero (h.positive r hr).ne' (pow_ne_zero _ hp.ne')))
  exact (h₁.prodMk h₂).prodMk (h.eigen.div (h.mass.mul (hc.pow 5))
    (fun r hr => mul_ne_zero (h.positive r hr).ne' (pow_ne_zero _ hp.ne')))

lemma cube_cont :
    ContinuousOn (fun r => (Ξ i r).M₃ B.d t) cubeSet ∧
      ∀ r, Box r → (Ξ i r).M₃ B.d t ≠ 0 := by
  have he (r) (hr : Box r) : (Ξ i r).M₃ B.d t = Minimum.mass B Ξ i r t :=
    (h.slice r hr).mass_eq.symm
  exact ⟨h.mass.congr he,fun r hr => (he r hr).symm ▸ (h.positive r hr).ne'⟩

lemma outputs (hc : ∀ r, Box r → ScalarModel.Center (Minimum.param B p A₀ Ξ κ i r t))
    (hm : ∀ r, Box r → (Ξ i r).m t = Minimum.objective B p A₀ Ξ κ i r t) :
    ContinuousOn (fun r => (Ξ i r).m t) cubeSet ∧
      ContinuousOn (fun r => (finish B p A₀ Ξ κ i r).s t) cubeSet := by
  have hp := h.param κ
  have hs := (h.mass.mul (continuousOn_const (c := (p.H i ^ κ)^5))).pow 2
  constructor
  · refine ContinuousOn.congr (f := fun r => Minimum.objective B p A₀ Ξ κ i r t) ?_ hm
    exact hs.mul (fun r hr => (hc r hr).value.continuousAt.comp_continuousWithinAt (f := fun s => Minimum.param B p A₀ Ξ κ i s t) (hp r hr))
  exact fun r hr => (hc r hr).reg.continuousAt.comp_continuousWithinAt (f := fun s => Minimum.param B p A₀ Ξ κ i s t) (hp r hr)

end Inputs


end Corner.PulseChart
