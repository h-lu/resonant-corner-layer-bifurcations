module
public import Resonant.ShapeAngle.Density

@[expose] public noncomputable section
namespace Corner.ShapeAngle
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {v : Normal} {M : Cylinder} {P : Revolution} {Y : ℝ → Cylinder}
  {F G : ℝ → Line} {f g : Line} {a b x h c r s u t C B ε δ ρ η : ℝ}
  {n m j i : ℕ} {K : Set ℝ} {W : ShapeJets} {p : ℝ × ℝ}
  {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

lemma slice {F : ℝ → ℝ → Z} (hf : SmoothPeriodic K F) (hr : ρ ∈ K) :
    ContDiff ℝ ∞ (F ρ) := contDiff_iff_contDiffAt.mpr fun t =>
  ((hf ρ hr).2 t).comp (f := fun x => (ρ,x)) t (contDiffAt_const.prodMk contDiffAt_id)

lemma angle_deriv (hf : TorusFamily P) (hr : ρ ∈ P.I) (t : ℝ) :
    HasDerivAt (angle P ρ) (ρ * density P ρ t) t := by
  have hc := (slice (smooth hf) hr).continuous
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_mul ρ

lemma increasing (hf : TorusFamily P) (hr : ρ ∈ P.I) : StrictMono (angle P ρ) := by
  apply strictMono_of_deriv_pos
  exact fun t => (angle_deriv hf hr t).deriv.symm ▸ mul_pos (pos hf hr) (positive hf hr t)

lemma translation (hf : TorusFamily P) (hr : ρ ∈ P.I) (t : ℝ) :
    angle P ρ (t+period) = angle P ρ t + period := by
  have he : ρ = period / ∫ x in (0:ℝ)..period, density P ρ x :=
    (hf.2.2.2.2.2.2 _ hr).1.2.2.2
  have hn : (∫ x in (0:ℝ)..period, density P ρ x) ≠ 0 := by
    intro hn
    rw [hn,div_zero] at he
    exact (pos hf hr).ne' he
  have hc := (slice (smooth hf) hr).continuous
  unfold angle
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 t)
    (hc.intervalIntegrable t (t+period)), ((smooth hf ρ hr).1.intervalIntegral_add_eq t 0),
    zero_add, mul_add,(eq_div_iff hn).mp he]

lemma onto (hf : TorusFamily P) (hr : ρ ∈ P.I) : Function.Surjective (angle P ρ) := by
  have hc : Continuous (angle P ρ) := continuous_iff_continuousAt.mpr fun t =>
    (angle_deriv hf hr t).continuousAt
  have hh : Function.Periodic (fun t => angle P ρ t - t) period := by
    intro t
    dsimp only
    rw [translation hf hr]
    ring
  intro x
  obtain ⟨j,hj,_⟩ := existsUnique_sub_zsmul_mem_Ico Curve.period_pos x (angle P ρ 0)
  rw [← translation hf hr,zero_add] at hj
  obtain ⟨t,ht⟩ := intermediate_value_univ 0 period hc (Ico_subset_Icc_self hj)
  refine ⟨t+j • period,?_⟩
  have he : angle P ρ (t+j • period) - (t+j • period) = angle P ρ t - t := hh.zsmul j t
  linarith

lemma right (hf : TorusFamily P) (hr : ρ ∈ P.I) (x : ℝ) : angle P ρ (inverse P ρ x) = x :=
  Function.rightInverse_invFun (onto hf hr) x

lemma shift (hf : TorusFamily P) (hr : ρ ∈ P.I) (x : ℝ) :
    inverse P ρ (x+period) = inverse P ρ x + period := by
  apply (increasing hf hr).injective
  rw [right hf hr,translation hf hr,right hf hr]

end Corner.ShapeAngle
