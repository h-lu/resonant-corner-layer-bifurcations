module
public import Resonant.ShellPolar.Tube

@[expose] public noncomputable section
namespace Corner.ShellPolar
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

open scoped ENNReal
open Tube
lemma finite (hN : 2 ≤ N) : IsFiniteMeasure ((area N).restrict (sphere N)) :=
  Tube.finite (geometry hN) (surface.symm.subset)

lemma compact : IsCompact (sphere N) := by
  simpa [sphere,Metric.sphere] using isCompact_sphere (0 : E N) 1

lemma measurable : MeasurableSet (sphere N) := compact.measurableSet

lemma sphere_sub : sphere N ⊆ (shell N).surface := surface.symm.subset

lemma prod_int (hN : 2 ≤ N) (hf : ContinuousOn f (shell N).closed) :
    Integrable (Tube.weighted (shell N) f)
      (((area N).restrict (sphere N)).prod (volume.restrict spanR)) := by
  rw [show volume.restrict spanR = volume.restrict spanC from
    Measure.restrict_congr_set Ioo_ae_eq_Icc]
  apply integrable_prod_on (geometry hN) compact sphere_sub isCompact_Icc
  apply Tube.weighted_cont (geometry hN) sphere_sub
  rwa [closed_shell]

lemma positive_integral (hN : 2 ≤ N) (hf : ContinuousOn f (shell N).closed) :
    (∫⁻ x in (shell N).Ω, ENNReal.ofReal (f x)) =
    ∫⁻ z, ENNReal.ofReal (Tube.weighted (shell N) f z)
      ∂((area N).restrict (sphere N)).prod (volume.restrict spanR) := by
  have := finite hN
  have ho := shell_open (N := N)
  have ht : ∀ t ∈ spanR, |t| < (full hN).R := fun _ he => abs_lt.mpr he
  have hg := ENNReal.measurable_ofReal.comp
    (indicator_meas ho.measurableSet (hf.mono subset_closure))
  have hw := prod_int hN hf
  rw [MeasureTheory.lintegral_prod (fun z => ENNReal.ofReal (Tube.weighted (shell N) f z))
    (ENNReal.measurable_ofReal.comp_aemeasurable hw.aemeasurable)]
  refine Eq.trans ?_ ((Tube.lintegral (geometry hN) (full hN) measurable sphere_sub
    measurableSet_Ioo ht hg).trans ?_)
  · rw [open_shell]
    refine setLIntegral_congr_fun ho.measurableSet fun x hx => ?_
    simp [hx]
  refine setLIntegral_congr_fun measurable fun y hy =>
    setLIntegral_congr_fun measurableSet_Ioo fun t htt => ?_
  have hp : (shell N).atR y t ∈ (shell N).Ω :=
    open_shell ▸ (show (shell N).atR y t ∈ (shell N).tube (sphere N) spanR from
      ⟨y,hy,t,htt,rfl⟩)
  simp [Tube.weighted,Tube.density,hp,ENNReal.ofReal_mul (jac_pos (geometry hN) (full hN)
    (sphere_sub hy) (ht _ htt)).le]

theorem integral (hN : 2 ≤ N) (hf : ContinuousOn f (shell N).closed) :
    (∫ x in (shell N).Ω, f x) =
      ∫ y in sphere N, (∫ t in spanR, jac (shell N) y t * f ((shell N).atR y t)) ∂area N := by
  have := finite hN
  have hw := prod_int hN hf
  have h := (hf.integrableOn_compact (μ := volume) (geometry hN).compact).mono_set subset_closure
  refine Eq.trans ?_ (integral_prod _ hw)
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part h,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hw,positive_integral hN hf]
  have he := positive_integral hN hf.neg
  simp only [Tube.weighted,Pi.neg_apply,mul_neg] at he ⊢
  rw [he]

end Corner.ShellPolar
