module
public import Resonant.Strip.Geometry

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


def drift (M : Cylinder) (p : Plane) : ℝ := p.1 * deriv M.a p.2 / M.a p.2
def logVal (M : Cylinder) (h : ℝ) (p : Plane) : ℝ := Real.log (valU M h p)
def rateZ (M : Cylinder) (h : ℝ) (p : Plane) : ℝ := fderiv ℝ (logVal M h) p (1,0)
def rateX (M : Cylinder) (h : ℝ) (p : Plane) : ℝ :=
  fderiv ℝ (logVal M h) p (0,1) - drift M p * rateZ M h p

namespace Valid
variable (H : Valid M h)
include H

lemma loc_smooth : ContDiff ℝ ∞ (loc M h) :=
  ((contDiff_const.mul (H.sm.comp contDiff_snd)).mul contDiff_fst).prodMk contDiff_snd

lemma valB_smooth : ContDiff ℝ ∞ (valB M h) := H.bs.comp H.loc_smooth

lemma valC_smooth (hp : InBand h p) : ContDiffAt ℝ ∞ (valC M h) p :=
  (H.cs (p := loc M h p) (H.cpos _ hp)).comp p H.loc_smooth.contDiffAt

lemma valU_pos (hp : InBand h p) : 0 < valU M h p :=
  (H.uc (p := loc M h p) (H.bpos _ hp) (H.cpos _ hp)).1

lemma valU_smooth (hp : InBand h p) : ContDiffAt ℝ ∞ (valU M h) p :=
  (H.uc (p := loc M h p) (H.bpos _ hp) (H.cpos _ hp)).2.comp p H.loc_smooth.contDiffAt

lemma drift_smooth : ContDiff ℝ ∞ (drift M) :=
  (contDiff_fst.mul (H.sm'.comp contDiff_snd)).div (H.sm.comp contDiff_snd) (fun _ => (H.pos _).ne')

lemma log_smooth (hp : InBand h p) : ContDiffAt ℝ ∞ (logVal M h) p :=
  (H.valU_smooth hp).log (H.valU_pos hp).ne'

lemma log_diff (hp : InBand h p) (q : Plane) :
    ContDiffAt ℝ ∞ (fun r => fderiv ℝ (logVal M h) r q) p :=
  (((H.log_smooth hp).fderiv_right (m := ∞) (by simp))).clm_apply contDiffAt_const

lemma rateZ_smooth (hp : InBand h p) : ContDiffAt ℝ ∞ (rateZ M h) p := H.log_diff hp _

lemma rateX_smooth (hp : InBand h p) : ContDiffAt ℝ ∞ (rateX M h) p :=
  (H.log_diff hp _).sub (H.drift_smooth.contDiffAt.mul (H.rateZ_smooth hp))

lemma logZ (hp : InBand h p) : dz (logU M h) p.1 p.2 = (rateZ M h p:ℂ) := by
  have hu := ((H.log_smooth hp).differentiableAt (by simp)).hasFDerivAt
  exact ((hu.comp_hasDerivAt p.1
    ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))).ofReal_comp).deriv

lemma logX (hp : InBand h p) : fixedR M (logU M h) p.1 p.2 = (rateX M h p:ℂ) := by
  have hu := ((H.log_smooth hp).differentiableAt (by simp)).hasFDerivAt
  have he : dx (logU M h) p.1 p.2 = (fderiv ℝ (logVal M h) p (0,1):ℂ) := by
    exact ((hu.comp_hasDerivAt p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))).ofReal_comp).deriv
  rw [fixedR,he,H.logZ hp,rateX,Complex.ofReal_sub,Complex.ofReal_mul]
  rfl

end Valid



lemma Periodic.deriv (hF : Periodic F) (q : Plane) :
    Periodic (fun r => fderiv ℝ F r q) := by
  have he : (fun r => F (r + (0,period))) = F := by
    funext ⟨z,x⟩
    rw [Prod.mk_add_mk,add_zero]
    exact hF z x
  intro z x
  have h : fderiv ℝ F ((z,x)+(0,period)) = fderiv ℝ F (z,x) := by
    rw [← fderiv_comp_add_right,he]
  simpa using congrArg (fun L : Plane →L[ℝ] ℝ => L q) h

namespace Valid

variable (H : Valid M h)
include H

lemma log_per : Periodic (logVal M h) := by
  intro z x
  simp only [logVal,valU,radius,H.per x,H.up _ x]

lemma rateZ_per : Periodic (rateZ M h) := H.log_per.deriv _

lemma rateX_per : Periodic (rateX M h) := by
  intro z
  apply Function.Periodic.sub (H.log_per.deriv _ z)
  apply Function.Periodic.mul _ (H.rateZ_per z)
  intro x
  simp only [drift,H.ap' x,H.per x]

end Valid


end Corner.Strip
