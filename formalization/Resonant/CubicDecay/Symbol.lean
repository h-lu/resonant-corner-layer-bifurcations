module
public import Resonant.CubicDecay.Leibniz
public import Resonant.Band.Values

@[expose] public noncomputable section
namespace Corner.CubicDecay
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Words
open Away WaveBounds
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {c C h t k a b z x : ℝ} {i j n m l : ℕ} {α β : ℂ}
  {f g u w : Wave} {s r : List Letter} {D : Letter} {p : Orbit.Plane}
  {A : RaySeries.Terms} {d₁ : Data 2} {D₁ : Set (Corner.E 2)}
  {ι : Type} {R : Regime ι} {F G : ι → Wave}
  {K B : Wave → ℝ} {φ : Orbit.Plane → ℂ}


open SupWave
variable {N : ι → ℕ} {Y : ι → Strip.Field} {P : Strip.Field}
  {X : ι → ℂ} {W : ι → Wave} {d : ℕ}

def blend (M : Cylinder) (h : ℝ) (P : Strip.Field) (p : Strip.Plane) : ℝ :=
  (1-switch M h p.1)*P (0,p.2) + switch M h p.1 * P (h*p.1,p.2)

lemma value (M : Cylinder) (h z x : ℝ) :
    blend M h (Band.src M) (z,x) = multiplier M h z x := by
  rw [blend,Band.src_zero]
  simp only [multiplier,Band.src,Band.bval,Band.uval,Function.comp_apply,Function.uncurry_apply_pair,
    Band.physical]
  rw [mul_right_comm h z,← mul_div_assoc]

lemma blend_bound (hm : ModelSmooth M) (hP : Band.Smooth P) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ p, |blend M h P p| ≤ C := by
  obtain ⟨C,hC⟩ := hP.bounded.exists_pos
  refine ⟨C,hC.1,?_⟩
  filter_upwards [Strip.valid hm,Band.freq.mp hC.2.bound] with h hh hc p
  have hb (z : ℝ) (hz : |z| ≤ 2*Rlog h) : |P (h*z,p.2)| ≤ C := by
    have ht := hc (z,p.2) hz
    rw [norm_one,mul_one] at ht
    exact ht
  have h₀ := hb 0 (by rw [abs_zero]; exact mul_nonneg two_pos.le hh.log.le)
  rw [mul_zero] at h₀
  by_cases hs : |p.1| ≤ 2*Rlog h
  · obtain ⟨h₁,h₂⟩ := hh.sw p.1
    unfold blend
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr h₂),abs_of_nonneg h₁]
    exact (add_le_add (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr h₂))
      (mul_le_mul_of_nonneg_left (hb _ hs) h₁)).trans_eq (by ring)
  simpa [blend,hh.off (le_of_not_ge hs)] using h₀

lemma angular_partial (hP : ContDiffAt ℝ ∞ P (z,x)) :
    HasDerivAt (fun t => P (z,t)) (slope .angle P (z,x)) x :=
  (hP.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_const x z).prodMk (hasDerivAt_id' x))

lemma blend_step (hm : ModelSmooth M) (hP : Band.Smooth P) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), Words.Multiplier (blend M h P) →
      slope .angle (blend M h P) = blend M h (slope .angle P) := by
  filter_upwards [Strip.valid hm,Band.freq.mp (Band.near.eventually hP.reg)] with h hh hr hM
  funext p
  obtain ⟨z,x⟩ := p
  rw [← (angular_partial hM.1.contDiffAt).deriv]
  by_cases hs : |z| ≤ 2*Rlog h
  · exact (((angular_partial (hP.at_zero x)).const_mul (1-switch M h z)).add
      ((angular_partial (hr (z,x) hs x)).const_mul (switch M h z))).deriv
  have ht : switch M h z = 0 := hh.off (le_of_not_ge hs)
  simpa [blend,ht] using (angular_partial (hP.at_zero x)).deriv

end Corner.CubicDecay
