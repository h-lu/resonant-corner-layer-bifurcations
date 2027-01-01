module
public import Resonant.OpTime.Rates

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


lemma log_smooth (hh : 0 < h) : ContDiffAt ℝ ∞ Rlog h :=
  ((contDiffAt_const.div contDiffAt_id hh.ne').log (one_div_pos.mpr hh).ne').pow 2

namespace Regular
variable (D : Regular M h)
include D

lemma rowZ (hp : InBand h p) (i : Axis) :
    ContDiffAt ℝ ∞ (fun q : ℝ × Plane => dZ M q.1 q.2 i) (h,p) := by
  fin_cases i
  · exact (D.z_reg hp).neg
  · exact contDiffAt_const
  · exact contDiffAt_const

lemma rowX (hp : InBand h p) (i : Axis) :
    ContDiffAt ℝ ∞ (fun q : ℝ × Plane => dX M q.1 q.2 i) (h,p) := by
  fin_cases i
  · exact (D.x_reg hp).neg
  · exact (D.drift_smooth.comp contDiff_snd).contDiffAt.neg
  · exact contDiffAt_const

lemma box (hp : InBand h p) (i j : Axis) :
    ContDiffAt ℝ ∞ (fun q : ℝ × Plane => Strip.curved M q.1 q.2 i j) (h,p) :=
  ((((D.fz p).mul (D.rowZ hp i)).mul (D.rowZ hp j)).add
    (((D.fx hp).mul (D.rowX hp i)).mul (D.rowX hp j))).add
    (((D.fv hp).mul contDiffAt_const).mul contDiffAt_const)

omit D in
lemma product (S : Scale) (M : Cylinder) (i j : Axis) :
    ContDiff ℝ ∞ (fun q : ℝ × Plane => Strip.flat S M q.1 q.2 i j) :=
  (contDiff_const.add ((((contDiff_fst.mul contDiff_const).pow 2).mul contDiff_const).mul
    contDiff_const)).add (((contDiff_const.mul (S.L.valid.smooth.comp
      contDiff_snd.fst)).mul contDiff_const).mul contDiff_const)

lemma switch_at (p : Plane) :
    ContDiffAt ℝ ∞ (fun q : ℝ × Plane => switch M q.1 q.2.1) (h,p) :=
  D.cut.2.1.contDiffAt.comp (f := fun q : ℝ × Plane => q.2.1 / Rlog q.1) (h,p)
    (contDiffAt_snd.fst.div ((log_smooth D.hp).comp (h,p) contDiffAt_fst) D.log.ne')

lemma corrected_at (S : Scale) (p : Plane) (i j : Axis) :
    ContDiffAt ℝ ∞ (Function.uncurry (fun t => correction S M t i j)) (h,p) := by
  by_cases hp : InBand h p
  · exact (D.switch_at p).mul ((D.box hp i j).sub (product S M i j).contDiffAt)
  have hf : ContinuousAt (fun q : ℝ × Plane => 2 * Rlog q.1) (h,p) :=
    continuousAt_const.mul ((log_smooth D.hp).comp (f := Prod.fst) (h,p) contDiffAt_fst).continuousAt
  have he : ∀ᶠ q : ℝ × Plane in 𝓝 (h,p), 2 * Rlog q.1 < |q.2.1| :=
    hf.eventually_lt
      continuousAt_snd.fst.abs (lt_of_not_ge hp)
  have hl : ∀ᶠ q : ℝ × Plane in 𝓝 (h,p), 0 < Rlog q.1 :=
    ((log_smooth D.hp).comp (f := Prod.fst) (h,p) contDiffAt_fst).continuousAt.eventually (lt_mem_nhds D.log)
  apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
  filter_upwards [he,hl] with q hq hh
  have hz : switch M q.1 q.2.1 = 0 := by
    by_contra hn
    have ht : |q.2.1 / Rlog q.1| < 2 :=
      abs_lt.mpr (D.cut.2.2.2 (subset_tsupport _ (show _ ∈ Function.support M.cutoff from hn)))
    rw [abs_div,abs_of_pos hh] at ht
    exact hq.not_ge ((div_lt_iff₀ hh).mp ht).le
  simp only [Function.uncurry,correction,mask,hz,zero_mul]

end Regular

end Corner.OpTime
