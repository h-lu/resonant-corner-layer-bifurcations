module
public import Resonant.Orbit.Exchange

@[expose] public noncomputable section
namespace Corner.Orbit
open Set Filter Topology MeasureTheory
open scoped ContDiff Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {f g w u : Wave} {U V W : WaveJet} {M : Cylinder} {v : Normal}
  {a b c h z x t ε : ℝ} {s : ℂ} {i j k m n : ℕ} {p q : ℝ × ℝ}
open Meridian
variable {S : Scale} {y y₁ : H} {v₀ v₁ : graph S.A}
variable {r r₀ r₁ : Param}
open scoped BoundedContinuousFunction ENNReal
variable {F G : Plane → ℝ}

variable {φ ψ : Plane → ℂ}

def edge (t : ℝ) : ℂ := (t:ℂ)-1

lemma edge_cont : Continuous edge := Complex.continuous_ofReal.sub continuous_const

lemma fundamental {F G : ℝ → ℂ} (hf : Continuous F) (hg : Continuous G)
    (hd : ∀ t, HasDerivAt F (G t) t) :
    (∫ t in pane, F t + edge t * G t) = F 0 := by
  have h (t : ℝ) (_ : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun s => edge s * F s) (F t + edge t * G t) t := by
    have hh : HasDerivAt edge 1 t := by
      have hd' := ((hasDerivAt_id' t).ofReal_comp.sub_const (1:ℂ))
      rw [Complex.ofReal_one] at hd'
      exact hd'
    have hk := hh.mul (hd t)
    rw [one_mul] at hk
    exact hk
  have hi : IntervalIntegrable (fun t => F t + edge t * G t) volume 0 1 := (hf.add (edge_cont.mul hg)).intervalIntegrable 0 1
  rw [pane,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt h hi]
  simp [edge]

def coefficientZ (p : Plane) := edge p.1
def coefficientX (p : Plane) := edge p.2

lemma coeffZ_cont : Continuous coefficientZ := edge_cont.comp continuous_fst
lemma coeffX_cont : Continuous coefficientX := edge_cont.comp continuous_snd

lemma line_reduce (hφ : Continuous φ) (hψ : Continuous ψ)
    (hd : ∀ z t, HasDerivAt (fun x => φ (z,x)) (ψ (z,t)) t) :
    (∫ p, φ p ∂tileMeasure) + (∫ p, coefficientX p * ψ p ∂tileMeasure) =
    ∫ z in pane, φ (z,0) := by
  have hi : Integrable (fun p => coefficientX p * ψ p) tileMeasure := tile_int (coeffX_cont.mul hψ)
  rw [← integral_add (tile_int hφ) hi,integral_prod (fun p : Plane => φ p + coefficientX p * ψ p) ((tile_int hφ).add hi)]
  apply integral_congr_ae
  filter_upwards with z
  exact fundamental (hφ.comp (continuous_const.prodMk continuous_id))
    (hψ.comp (continuous_const.prodMk continuous_id)) (hd z)

lemma square_reduce {F G U V : Plane → ℂ}
    (hf : Continuous F) (hg : Continuous G) (hu : Continuous U) (hv : Continuous V)
    (hd : ∀ z x, HasDerivAt (fun t => F (t,x)) (G (z,x)) z)
    (he : ∀ z x, HasDerivAt (fun t => F (z,t)) (U (z,x)) x)
    (hk : ∀ z x, HasDerivAt (fun t => G (z,t)) (V (z,x)) x) :
    ((∫ p, F p ∂tileMeasure) + (∫ p, coefficientX p * U p ∂tileMeasure)) +
    ((∫ p, coefficientZ p * G p ∂tileMeasure) +
      (∫ p, coefficientX p * (coefficientZ p * V p) ∂tileMeasure)) = F (0,0) := by
  have hl := line_reduce (coeffZ_cont.mul hg) (coeffZ_cont.mul hv)
    (fun z x => (hk z x).const_mul (edge z))
  simp only [Pi.mul_apply] at hl
  rw [line_reduce hf hu he,hl,← integral_add]
  · exact fundamental (hf.comp (continuous_id.prodMk continuous_const))
      (hg.comp (continuous_id.prodMk continuous_const)) (fun z => hd z 0)
  · exact (hf.comp (continuous_id.prodMk continuous_const)).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  · exact ((coeffZ_cont.mul hg).comp (continuous_id.prodMk continuous_const)).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self


end Corner.Orbit
