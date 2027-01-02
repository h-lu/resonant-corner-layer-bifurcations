module
public import Resonant.Strip.Coefficients

@[expose] public noncomputable section
namespace Corner.Strip
open Set Filter Topology MeasureTheory
open scoped ContDiff Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {f g w u : Wave} {U V W : WaveJet} {M : Cylinder} {v : Normal}
  {a b c h z x t ε : ℝ} {s : ℂ} {i j k m n : ℕ} {p q : ℝ × ℝ}
open Meridian
variable {S : Scale}
variable {F G : Field}
namespace Valid
variable (H : Valid M h)
include H


lemma zero_pos (x : ℝ) : 0 < M.U 0 x := by
  simpa only [valU,radius,mul_zero] using H.valU_pos (H.inside x)

lemma nzero_smooth : ContDiff ℝ ∞ (Nzero M) := by
  have hc : ContDiff ℝ ∞ (M.U 0) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    have hs := H.valU_smooth (H.inside x)
    have he : M.U 0 = valU M h ∘ (fun x => (0,x)) := by funext x; simp [valU,radius]
    rw [he]
    exact hs.comp x (contDiffAt_const.prodMk contDiffAt_id)
  exact (H.sm.pow 2).div hc (fun x => (H.zero_pos x).ne')

lemma nzero_per : Function.Periodic (Nzero M) period := by
  intro x
  simp only [Nzero,H.per x,H.up _ x]

lemma nzero_in : Inside h (fun p => Nzero M p.2) :=
  ⟨fun _ _ => (H.nzero_smooth.comp contDiff_snd).contDiffAt,fun _ _ => H.nzero_per⟩

lemma nzero_mul (hf : rapidWave f) : rapidWave (fun z x => (Nzero M x:ℂ) * f z x) := by
  let d : ℝ → ℂ := fun x => (Nzero M x:ℂ)
  have hs : ContDiff ℝ ∞ d := Complex.ofRealCLM.contDiff.comp H.nzero_smooth
  have hp : Function.Periodic d period := H.nzero_per.comp Complex.ofReal
  have ht : ContDiff ℝ ∞ (Function.uncurry (angular d)) := hs.comp contDiff_snd
  have hw : rapidWave (f * angular d) :=
    ⟨hf.1.mul ht,fun z => (hf.2.1 z).mul hp,
      fun i j => (bounds hf j).mul (circle_bound hs hp) hf.1 ht i⟩
  rw [mul_comm] at hw
  exact hw

lemma mult_rapid (hf : rapidWave f) : rapidWave (fun z x => (multiplier M h z x:ℂ)*f z x) := by
  let G := fun p => (valB M h p)^2 / valU M h p - Nzero M p.2
  have hg : Inside h G := ((H.vb.pow 2).div H.vu (fun _ hp => (H.valU_pos hp).ne')).sub H.nzero_in
  have he : (fun z x => (multiplier M h z x:ℂ)*f z x) =
      (fun z x => (Nzero M x:ℂ)*f z x) + asWave (mask M h G) * f := by
    funext z x
    simp only [multiplier,asWave,mask,G,valU,valB,radius,Pi.add_apply,Pi.mul_apply]
    push_cast
    ring
  rw [he]
  exact add_rapid (H.nzero_mul hf) (mul_rapid (hg.masked H).rapid hf)

end Valid


end Corner.Strip
