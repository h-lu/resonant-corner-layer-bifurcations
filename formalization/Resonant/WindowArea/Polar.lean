module
public import Resonant.WindowRate.Points

@[expose] public noncomputable section
namespace Corner.WindowArea
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {Y : Cylinder} {L : Levels} {ψ : Traveling}
    {N k n m j i M : ℕ} {a b c r s t C A B H p θ ε δ ρ η h x y D : ℝ}
    {d : Data N} {U : Family N} {f : Field N} {σ : Bool}
open Centers MeanWindow SingularPatch
open scoped ENNReal
open WindowGap
variable {ι X : Type} {I : Set ℝ} {V : ι → Set ℝ} {R : ℝ} {z : ℕ → ℕ → ℝ}
open WindowSum
variable {S : Scheme v Y L p} {T C₀ : ℝ} {gen : Bool} {K : Set ℝ}
open WindowRate
open scoped Real
variable {q : ℝ × ℝ → ℝ≥0∞} {w : ℝ≥0∞}

def ringRange (v : Normal) := Ioo (Real.sqrt v.a/2) (Real.sqrt v.a)

def arc (v : Normal) (a b : ℝ) := ringRange v ×ˢ Ioo a b

def integrand (q : ℝ × ℝ → ℝ≥0∞) (z : ℝ × ℝ) :=
  ENNReal.ofReal z.1 * q (polarCoord.symm z)

lemma radial (hv : Calibrated v) :
    (∫⁻ r in ringRange v, ENNReal.ofReal r) = ENNReal.ofReal (3*v.a/8) := by
  have hp := hv.a_pos
  have hr := Real.sqrt_pos.mpr hp
  have hi : IntegrableOn (fun r : ℝ => r) (ringRange v) volume :=
    (continuous_id.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hn : ∀ᵐ r ∂volume.restrict (ringRange v), 0 ≤ r :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ h => (half_pos hr).le.trans h.1.le
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn,ringRange,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc,← intervalIntegral.integral_of_le (half_lt_self hr).le,
    integral_id]
  congr 1
  nlinarith [Real.sq_sqrt hp.le]

lemma sector (hv : Calibrated v) (w : ℝ≥0∞) :
    (∫⁻ z in arc v a b, ENNReal.ofReal z.1 * w) =
      ENNReal.ofReal (3*v.a/8) * w * ENNReal.ofReal (b-a) := by
  rw [arc,Measure.volume_eq_prod,setLIntegral_prod _ (by fun_prop)]
  simp_rw [setLIntegral_const,Real.volume_Ioo]
  rw [lintegral_mul_const _ (by fun_prop),lintegral_mul_const _ (by fun_prop),radial hv]

lemma arc_mem : MeasurableSet (arc v a b) :=
  measurableSet_Ioo.prod measurableSet_Ioo

lemma subset (hv : Calibrated v) (ha : 0 ≤ a) (hb : b ≤ π/2) :
    arc v a b ⊆ polarCoord.target := by
  intro z hz
  exact ⟨(half_pos (Real.sqrt_pos.mpr hv.a_pos)).trans hz.1.1,
    (neg_lt_zero.mpr Real.pi_pos).trans (ha.trans_lt hz.2.1),
    hz.2.2.trans_le (hb.trans (half_lt_self Real.pi_pos).le)⟩

lemma compare (hv : Calibrated v)
    (hh : ∀ r ∈ ringRange v, ∀ t ∈ Ioo a b, w ≤ q (r*Real.cos t,r*Real.sin t)) :
    ENNReal.ofReal (3*v.a/8) * w * ENNReal.ofReal (b-a) ≤
      ∫⁻ z in arc v a b, integrand q z := by
  rw [← sector hv]
  exact setLIntegral_mono' arc_mem (fun z hz => mul_le_mul_right (hh _ hz.1 _ hz.2) _)

lemma full (hv : Calibrated v) (hh : ∀ r ∈ ringRange v, ∀ t ∈ Ioo 0 (π/2),
    w ≤ q (r*Real.cos t,r*Real.sin t)) :
    ENNReal.ofReal (3*v.a/8) * w * ENNReal.ofReal (π/2) ≤ ∫⁻ z, q z := by
  have h := compare hv hh
  rw [sub_zero] at h
  rw [← lintegral_comp_polarCoord_symm]
  exact h.trans (lintegral_mono_set (subset hv le_rfl le_rfl))

end Corner.WindowArea
