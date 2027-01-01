module
public import Resonant.FibreCurve.Power

@[expose] public noncomputable section
namespace Corner.FibreCurve
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Strip Band Shear Asymptotics
variable {N : ℕ} {d : Data N} {D : Set (Corner.E N)} {U : Family N} {Y : Coeff N}
  {v : Normal} {M : Cylinder} {P : ℝ → Corner.E N} {G : Strip.Field}
  {z t h x : ℝ} {p : Plane} {q : Point} {k j i n m : ℕ}

namespace Trace
variable (H : Trace v d D U Y M P G)
include H


open FormSpeed

lemma correction : Tame (fun t p => t^2 * G (t*p.1,p.2)) := by
  simp only [sq]
  exact (Tame.time.mul Tame.time).mul (slide_tame H.addend)

lemma diff :
    ∀ᶠ q in Band.limit, DifferentiableAt ℝ (fun t => raw d U P M t q.p) q.h := by
  filter_upwards [FormSpeed.differentiable H.model,H.correction.diff] with q ha hb
  convert ha.sub hb using 2
  rw [Pi.sub_apply,H.eqn,add_sub_cancel_right]

lemma rate : Shear.Poly (obs (dot (raw d U P M))) := by
  obtain ⟨C,hC,hb⟩ := H.expansion.2.2.2 0 1 0 0
  have ht : Shear.Poly (stretch M) := (a_poly H.frame).mul Shear.Poly.space
  apply dominated ((Shear.Poly.const C).mul ((Shear.Poly.const 1).add (ht.pow 2)))
  filter_upwards [Band.tend.eventually hb,fit H.frame,Band.pos,H.diff] with q hh hf hp hd'
  have hi := hh _ (H.surf q.p.2) _ hf
  have hk : |logD 1 (fun t => raw d U P M t q.p) q.h| ≤ C*q.h*(1+stretch M q^2) := by
    simpa only [covNorm,cov,iteratedDeriv_zero,Finset.univ_unique,Finset.sum_singleton,
      Real.sqrt_sq_eq_abs,jetError,Nat.zero_add,Finset.sum_range_one,pow_zero,pow_one,one_mul,
      logD,iteratedDeriv_one,deriv_sub_const,raw,stretch,mul_assoc,Real.sq_sqrt
        (show 0 ≤ 1+(M.a q.p.2*q.p.1)^2 by positivity)] using hi
  rw [RefBuild.log_one hd',abs_mul,abs_of_pos hp] at hk
  apply le_of_mul_le_mul_left _ hp
  exact hk.trans_eq (by ring)

lemma tame : FormSpeed.Tame (FormSpeed.difference v M) := by
  have hr : Tame (raw d U P M) := ⟨(Peel.Jet.series H.source).poly,H.rate,H.diff⟩
  have ho : Tame (pot M) := (hr.add H.correction).congr
    (Eventually.of_forall fun q => Eventually.of_forall fun t => H.eqn t q.p)
  have he (p : Plane) (t : ℝ) : FormSpeed.difference v M t p =
      M.a p.2^2 * pot M t p - 2*v.lower p.1 := by
    simp [FormSpeed.difference,fV,valB,Cylinder.b,H.plane]
  have ht : ∀ᶠ q in Band.limit, HasDerivAt (fun t => FormSpeed.difference v M t q.p)
      (M.a q.p.2^2 * obs (dot (pot M)) q) q.h := by
    filter_upwards [ho.diff] with q hq
    simp_rw [he]
    exact (hq.hasDerivAt.const_mul _).sub_const _
  exact ⟨H.linear.poly,poly_eq (((a_poly H.frame).pow 2).mul ho.rate)
    (ht.mono fun _ h => h.deriv.symm),ht.mono fun _ h => h.differentiableAt⟩

open TubeJets

lemma controlled {ι : Type} (R : Away.Regime ι) :
    Controlled R (fun i => pot M (R.h i)) := by
  have ha : Controlled R (fun i => raw d U P M (R.h i)) := by
    intro u hu n
    have hw : JetPull.Tube R (fun i => slice (u i)) := hu.mono fun _ hi => in_box hi
    have he := TubeJets.reference (M := M) H.cal H.geo H.lab H.lab H.ref H.panel hw n
    exact Mixed.Run.pre slice he
  have ht := Controlled.time R
  rw [show (fun i => pot M (R.h i)) =
    (fun i p => raw d U P M (R.h i) p + (R.h i * R.h i)*G (Band.rescale (R.h i) p)) by
      funext i p; rw [H.eqn,sq]; rfl]
  exact ha.add ((ht.mul ht).mul (TubeJets.smooth H.addend R))

end Trace

end Corner.FibreCurve
