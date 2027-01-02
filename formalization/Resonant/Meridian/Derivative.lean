module
public import Resonant.Meridian.Decay

@[expose] public noncomputable section
namespace Corner.Meridian
open Set Filter Topology MeasureTheory
open scoped ContDiff Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {f g w u : Wave} {U V W : WaveJet} {M : Cylinder} {v : Normal}
  {a b c h z x t ε : ℝ} {s : ℂ} {i j k m n : ℕ} {p q : ℝ × ℝ}

variable {y y' w₀ : H}


def diff (p : ℝ × ℝ) (f : Wave) : Wave := fun z x => fderiv ℝ (Function.uncurry f) (z,x) p

lemma dz_eq (hf : rapidWave f) : dz f = diff (1,0) f := by
  ext z x
  exact ((hf.1.differentiable (by simp) (z,x)).hasFDerivAt.comp_hasDerivAt z
    ((hasDerivAt_id' z).prodMk (hasDerivAt_const z x))).deriv

lemma dx_eq (hf : rapidWave f) : dx f = diff (0,1) f := by
  ext z x
  exact ((hf.1.differentiable (by simp) (z,x)).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_const x z).prodMk (hasDerivAt_id' x))).deriv

lemma has_dz (hf : rapidWave f) (z x : ℝ) :
    HasDerivAt (fun t => f t x) (dz f z x) z := by
  rw [dz_eq hf]
  exact (hf.1.differentiable (by simp) (z,x)).hasFDerivAt.comp_hasDerivAt z
    ((hasDerivAt_id' z).prodMk (hasDerivAt_const z x))

lemma has_dx (hf : rapidWave f) (z x : ℝ) : HasDerivAt (f z) (dx f z x) x := by
  rw [dx_eq hf]
  exact (hf.1.differentiable (by simp) (z,x)).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_const x z).prodMk (hasDerivAt_id' x))

lemma diff_periodic (hf : rapidWave f) (p : ℝ × ℝ) (z : ℝ) :
    Function.Periodic (diff p f z) period := by
  let F := Function.uncurry f
  have he : (fun q => F (q + (0,period))) = F := by
    ext ⟨s,t⟩
    simpa [F] using hf.2.1 s t
  intro x
  have h := (hf.1.differentiable (by simp) ((z,x)+(0,period))).hasFDerivAt.comp (z,x)
    ((hasFDerivAt_id (z,x)).add_const (0,period))
  change HasFDerivAt (fun q => F (q + (0,period))) _ (z,x) at h
  rw [he] at h
  have hh := congrArg (fun T : (ℝ × ℝ) →L[ℝ] ℂ => T p) h.fderiv
  simpa [F,diff] using hh.symm

lemma diff_rapid (hf : rapidWave f) (p : ℝ × ℝ) : rapidWave (diff p f) := by
  let L : ((ℝ × ℝ) →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ p
  have ht := hf.1.fderiv_right (m := ∞) (by simp)
  refine ⟨L.contDiff.comp ht,diff_periodic hf p,fun i j => ?_⟩
  obtain ⟨C,hC,hb⟩ := hf.2.2 (i+1) j
  refine ⟨(‖L‖+1)*C,by positivity,fun z x => ?_⟩
  change (1+|z|)^j * ‖iteratedFDeriv ℝ i (L ∘ fderiv ℝ (Function.uncurry f)) (z,x)‖ ≤ _
  rw [L.iteratedFDeriv_comp_left ht.contDiffAt (by simp)]
  refine (mul_le_mul_of_nonneg_left (L.norm_compContinuousMultilinearMap_le _) (by positivity)).trans ?_
  rw [norm_iteratedFDeriv_fderiv,mul_left_comm]
  exact mul_le_mul (by linarith) (hb z x) (by positivity) (by positivity)

lemma dz_rapid (hf : rapidWave f) : rapidWave (dz f) := (dz_eq hf).symm ▸ diff_rapid hf _
lemma dx_rapid (hf : rapidWave f) : rapidWave (dx f) := (dx_eq hf).symm ▸ diff_rapid hf _


end Corner.Meridian
