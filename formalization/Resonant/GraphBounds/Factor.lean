module
public import Resonant.Words.Commute

@[expose] public noncomputable section
namespace Corner.GraphBounds
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {F G : Line} {a b C h z x t k : ℝ} {i j n m l : ℕ} {α β : ℂ}
  {f g u w : Wave} {p q : Plane} {I J : Axis}
open Words
variable {d e : Letter} {s r : List Letter} {P Q : Strip.Field}
variable {y y' : H} {c : ℝ} {T U : Words.Pairing}


def size (S : Scale) (f : Wave) : ℝ := if hf : rapidWave f then ‖Meridian.lift S hf‖ else 0

lemma size_eq (S : Scale) (hf : rapidWave f) : size S f = ‖Meridian.lift S hf‖ := by
  rw [size,dite_eq_left hf]

lemma size_nn (S : Scale) (f : Wave) : 0 ≤ size S f := by
  unfold size
  split <;> simp

lemma slot_le (S : Scale) (hf : rapidWave f) (I : Axis) :
    ‖slot S I (Meridian.lift S hf)‖ ≤ size S f := by
  rw [size_eq S hf]
  obtain ⟨h₀,h₁,h₂,_⟩ := graph_bounds (Meridian.lift S hf)
  fin_cases I
  · exact h₀
  · exact h₁
  · exact h₂

lemma volume_bound (hg : Rep y g) (hf : Rep y' f) :
    (∫ p, ‖g p.1 p.2‖ * ‖f p.1 p.2‖ ∂meridianMeasure) ≤ ‖y‖ * ‖y'‖ := by
  have he : ENNReal.ofReal 2 = 2 := by norm_num
  have h₁ : MemLp (Function.uncurry g) (ENNReal.ofReal 2) meridianMeasure := he.symm ▸ hg.mem
  have h₂ : MemLp (Function.uncurry f) (ENNReal.ofReal 2) meridianMeasure := he.symm ▸ hf.mem
  refine (integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two h₁ h₂).trans_eq ?_
  simp only [Real.rpow_two,← Real.sqrt_eq_rpow]
  change Real.sqrt (mass g) * Real.sqrt (mass f) = _
  rw [hg.mass_eq,hf.mass_eq,Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _)]

lemma domination (hg : rapidWave g) (hf : rapidWave f) (hu : Rep y u) (hw : Rep y' w)
    (he : ∀ z x, ‖g z x‖ * ‖f z x‖ ≤ ‖u z x‖ * ‖w z x‖) :
    period * ‖bracket g f‖ ≤ ‖y‖ * ‖y'‖ := by
  have hp := Meridian.positive
  rw [integral_pair (mem hg) (mem hf),norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hp,mul_div_cancel₀ _ hp.ne']
  refine (norm_integral_le_integral_norm _).trans (le_trans ?_ (volume_bound hu hw))
  have ht : Integrable (fun p => ‖u p.1 p.2‖ * ‖w p.1 p.2‖) meridianMeasure := by
    simpa only [Function.uncurry,Meridian.prod,norm_mul,norm_star] using
      (prod_int hu.mem hw.mem).norm
  refine integral_mono (prod_int (mem hg) (mem hf)).norm ht fun p => ?_
  simp only [Function.uncurry,Meridian.prod,norm_mul,norm_star]
  exact he _ _


end Corner.GraphBounds
