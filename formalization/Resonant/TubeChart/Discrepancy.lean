module
public import Resonant.TubeChart.Inputs

@[expose] public noncomputable section
namespace Corner.TubeChart
open Set Filter Topology MeasureTheory JetPull OrthogonalTube
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {N : ℕ} {δ : Data N} {M : Cylinder} {ν : Normal} {U : Family N}
  {Γ : Set (E N)} {Y : ℝ → ℝ → E N} {p q : Slot} {a b c h r s t x y z ρ φ θ : ℝ}
  {W : ℝ → E N} {u v w : E N} {f : Revolution} {g : Placement}
variable {l : ℕ} {P₀ : Feet N l} {𝓜 : Fin l → Cylinder} {β : Field N} {j k : Fin l}
  {ι : Type} {R₀ : Away.Regime ι} {w₀ : ι → Slot} {n : ℕ} {S : Meridian.Scale}


lemma miss_cost (hs : Summed ν M δ Γ U Y) (hw : JetPull.Tube R₀ w₀) (k : ℕ) :
    Away.Cost R₀ true
      (fun i => iteratedFDeriv ℝ k (miss δ U M (tube δ Y) (R₀.h i)) (w₀ i)) := by
  intro K
  let L := max K 0
  obtain ⟨C,hC,hb⟩ := hs.2 k 0 (L+1)
    (by have : 0 ≤ L := le_max_right _ _; linarith)
  have ht : Tendsto (fun i => C * R₀.h i) R₀.l (𝓝 0) := by
    simpa only [mul_zero] using R₀.zero.const_mul C
  filter_upwards [hw,R₀.down.eventually hb,R₀.scale,
    ht.eventually (Iic_mem_nhds one_pos)] with i hi he hh h
  have he' := he _ hi (w₀ i).2.1 (w₀ i).2.2
  refine le_trans (b := C * R₀.h i ^ (L+1)) ?_ ?_
  · simpa only [logD,iteratedDeriv_zero,Real.exp_zero,mul_one] using! he'
  · rw [Real.rpow_add hh.1,Real.rpow_one,mul_comm (R₀.h i ^ L),← mul_assoc]
    exact (mul_le_of_le_one_left (Real.rpow_nonneg hh.1.le _) h).trans
      (Real.rpow_le_rpow_of_exponent_ge hh.1 hh.2 (le_max_left _ _))

lemma Assembly.error (A : Assembly ν δ Γ U P₀ 𝓜 β) (j) (hw : JetPull.Tube R₀ w₀) (n) :
    Mixed.Path R₀ w₀ true n
      (fun i => miss δ U (𝓜 j) (tube δ (P₀ j)) (R₀.h i)) := by
  have H := A.sector j
  have hp := TubeJets.reference A.calibrated A.geometry H.label A.label A.reference H.panel hw n
  exact Mixed.Run.of_iterated
    (((TubeJets.lift_smooth H.model hw).and hp.reg).mono fun i hi => hi.1.sub hi.2)
    (fun k _ => miss_cost H.summed hw k)


end Corner.TubeChart
