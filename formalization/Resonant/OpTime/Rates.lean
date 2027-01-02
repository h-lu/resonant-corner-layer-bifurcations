module
public import Resonant.OpTime.Local

@[expose] public noncomputable section
namespace Corner.OpTime
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {P Q : Problem S}
  {u w y : graph S.A} {A B T : Op S} {k i j n m : ℕ}
  {a b c h s t C K r δ ρ ε : ℝ} {M : Cylinder} {v : Normal} {L : Levels}
open Strip
variable {p : Plane} {i₀ j₀ : Axis}


structure Regular (M : Cylinder) (h : ℝ) : Prop extends Valid M h where
  joint : ∀ p, InBand h p → ContDiffAt ℝ ∞ (Function.uncurry (pot M)) (h,p)

lemma regular (hm : ModelSmooth M) : ∀ᶠ h in 𝓝[>] (0:ℝ), Regular M h := by
  have hd := Strip.valid hm
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,ht⟩ := hm
  filter_upwards [hd,ht] with h he hs
  exact ⟨he,fun p hp => (hs p.1 hp).2 _⟩

lemma slice {F : ℝ → Plane → ℝ} (hf : ContDiffAt ℝ ∞ (Function.uncurry F) (h,p))
    (r : Plane) : ContDiffAt ℝ ∞ (fun w : ℝ × Plane => fderiv ℝ (F w.1) w.2 r) (h,p) := by
  have hh : ContDiffAt ℝ ∞ (Function.uncurry fun w : ℝ × Plane => F w.1) ((h,p),p) :=
    hf.comp (f := fun w : (ℝ × Plane) × Plane => (w.1.1,w.2)) ((h,p),p)
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact (hh.fderiv (g := Prod.snd) (m := ∞) contDiffAt_snd (by simp)).clm_apply contDiffAt_const

namespace Regular
variable (D : Regular M h)
include D

lemma loc_reg : ContDiff ℝ ∞ (Function.uncurry (loc M)) :=
  ((contDiff_fst.mul (D.sm.comp contDiff_snd.snd)).mul contDiff_snd.fst).prodMk contDiff_snd.snd

lemma b_reg : ContDiff ℝ ∞ (Function.uncurry (valB M)) := D.bs.comp D.loc_reg

lemma c_reg (hp : InBand h p) : ContDiffAt ℝ ∞ (Function.uncurry (valC M)) (h,p) :=
  (D.cs (p := loc M h p) (D.cpos _ hp)).comp (f := Function.uncurry (loc M))
    (h,p) D.loc_reg.contDiffAt

lemma log_reg (hp : InBand h p) : ContDiffAt ℝ ∞ (Function.uncurry (logVal M)) (h,p) :=
  ((D.uc (p := loc M h p) (D.bpos _ hp) (D.cpos _ hp)).2.comp
    (f := Function.uncurry (loc M)) (h,p) D.loc_reg.contDiffAt).log (D.valU_pos hp).ne'

lemma z_reg (hp : InBand h p) : ContDiffAt ℝ ∞ (Function.uncurry (rateZ M)) (h,p) :=
  slice (D.log_reg hp) _

lemma x_reg (hp : InBand h p) : ContDiffAt ℝ ∞ (Function.uncurry (rateX M)) (h,p) :=
  (slice (D.log_reg hp) _).sub ((D.drift_smooth.comp contDiff_snd).contDiffAt.mul (D.z_reg hp))

lemma fz (p : Plane) : ContDiffAt ℝ ∞ (Function.uncurry (fZ M)) (h,p) :=
  (D.b_reg.contDiffAt.div (D.sm.comp contDiff_snd.snd).contDiffAt (D.pos _).ne').pow _

lemma fx (hp : InBand h p) : ContDiffAt ℝ ∞ (Function.uncurry (fX M)) (h,p) :=
  (((contDiffAt_fst.mul contDiffAt_const).mul D.b_reg.contDiffAt).div
    ((D.sm.comp contDiff_snd.snd).contDiffAt.mul (D.c_reg hp)) (mul_pos (D.pos _) (D.cpos _ hp)).ne').pow _

lemma fv (hp : InBand h p) : ContDiffAt ℝ ∞ (Function.uncurry (fV M)) (h,p) :=
  (D.b_reg.contDiffAt.pow _).mul (D.joint p hp)

end Regular

end Corner.OpTime
