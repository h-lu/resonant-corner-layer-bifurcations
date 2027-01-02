module
public import Resonant.Meridian.Derivative

@[expose] public noncomputable section
namespace Corner.Meridian
open Set Filter Topology MeasureTheory
open scoped ContDiff Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {f g w u : Wave} {U V W : WaveJet} {M : Cylinder} {v : Normal}
  {a b c h z x t ε : ℝ} {s : ℂ} {i j k m n : ℕ} {p q : ℝ × ℝ}

variable {y y' w₀ : H}


lemma integral_pair (hf : WaveL2 f) (hg : WaveL2 g) :
    bracket f g = (∫ p, Function.uncurry (prod f g) p ∂meridianMeasure) / (period:ℂ) :=
  cyl_eq (prod_int hf hg)

lemma parts_z (hf : rapidWave f) (hg : rapidWave g) :
    bracket (dz f) g + bracket f (dz g) = 0 := by
  have h₁ := prod_int (mem hf) (mem (dz_rapid hg))
  have h₂ := prod_int (mem (dz_rapid hf)) (mem hg)
  have h₃ := prod_int (mem hf) (mem hg)
  rw [add_comm,← eq_neg_iff_add_eq_zero,integral_pair (mem hf) (mem (dz_rapid hg)),
    integral_pair (mem (dz_rapid hf)) (mem hg),← neg_div]
  unfold meridianMeasure at *
  rw [integral_prod_symm _ h₁,integral_prod_symm _ h₂,← integral_neg]
  apply congrArg (· / (period:ℂ))
  apply integral_congr_ae
  filter_upwards [h₁.prod_left_ae,h₂.prod_left_ae,h₃.prod_left_ae] with x ha hb hc
  exact integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun z => star (f z x)) (v := fun z => g z x)
    (u' := fun z => star (dz f z x)) (v' := fun z => dz g z x)
    (fun z _ => (has_dz hf z x).star) (fun z _ => has_dz hg z x) ha hb hc

lemma slice_cont (hf : rapidWave f) (z : ℝ) : Continuous (f z) :=
  hf.1.continuous.comp (continuous_const.prodMk continuous_id)

lemma on_circle (hf : rapidWave f) (hg : rapidWave g) (z : ℝ) :
    (∫ x in Ico 0 period, star (f z x)*dx g z x) =
      - ∫ x in Ico 0 period, star (dx f z x)*g z x := by
  rw [integral_Ico_eq_integral_Ioc,integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le positive.le,← intervalIntegral.integral_of_le positive.le]
  have ht := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun x => star (f z x)) (v := g z) (u' := fun x => star (dx f z x)) (v' := dx g z)
    (fun x _ => (has_dx hf z x).star) (fun x _ => has_dx hg z x)
    (a := 0) (b := period) ((slice_cont (dx_rapid hf) z).star.intervalIntegrable _ _)
    ((slice_cont (dx_rapid hg) z).intervalIntegrable _ _)
  have he (u : Wave) (hu : rapidWave u) : u z period = u z 0 := by simpa using hu.2.1 z 0
  simpa only [he f hf,he g hg,sub_self,zero_sub] using ht

lemma parts_x (hf : rapidWave f) (hg : rapidWave g) :
    bracket (dx f) g + bracket f (dx g) = 0 := by
  have h₁ := prod_int (mem hf) (mem (dx_rapid hg))
  have h₂ := prod_int (mem (dx_rapid hf)) (mem hg)
  rw [add_comm,← eq_neg_iff_add_eq_zero,integral_pair (mem hf) (mem (dx_rapid hg)),
    integral_pair (mem (dx_rapid hf)) (mem hg),← neg_div]
  unfold meridianMeasure at *
  rw [integral_prod _ h₁,integral_prod _ h₂,← integral_neg]
  exact congrArg (· / (period:ℂ)) (integral_congr_ae (Eventually.of_forall (on_circle hf hg)))

theorem domain (hf : rapidWave f) : WaveDomain (waveJet f) :=
  ⟨mem hf,mem (dz_rapid hf),mem (dx_rapid hf),confine_mem hf,fun _ hw => ⟨parts_z hw hf,parts_x hw hf⟩⟩


end Corner.Meridian
