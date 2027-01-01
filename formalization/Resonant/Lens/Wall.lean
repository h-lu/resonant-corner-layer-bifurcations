module
public import Resonant.Lens.Exterior
public import Resonant.Reference.OuterBounds

@[expose] public noncomputable section
namespace Corner.Lens
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Outside RefBuild Mobile Shore Sample NormalODE
variable {N : ℕ} {d e : Data N} {x y : E N} {s t r : ℝ} {i j k m : ℕ}
    {p q g : Field N} {ι κ X Y Z : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
open Gauge OuterPath
variable {M : Setup N} {L L' A B : ℝ} {v : Normal} {R : Whorl.Branches M.P v}
variable {b : ι → Probe M} {p₀ : Probe M} {f g u w : Piece N}
variable {V : OuterPath.Sequence N} {W : Profile N}


def firstWall (M : Setup N) : Piece N :=
  fun a _ => headTerm (edge M a) (distance M a)

namespace Range
variable (H : Range b L) (hv : OuterPath.Built M V)
include H hv

lemma bulk_error (k : ℕ) : Cost b L (k+1) (residualOf (bulkPart M V k)) := by
  have hf := ((eps_power b L k).times (H.leftover hv k) (C := k+3) (by simp)).normalized
  have hg := ((H.basic hv k).equation H.nonneg H.upper).normalized
  refine Cost.extend (g := residualOf (bulkPart M V k)) (hf.lower (by linarith)) hg H.member ?_
  intro i z hz hx
  let a := (b i).c.run z.2.1
  have hp := ((M.fits _ (b i).spot.member).mean (a.d.p)).phase_ok a.valid
  have hh := hv.outer (b i).spot.member z.2.1
  have he := hh.residual (d := a.d) (core_open a.valid) (core_off a.d)
    (fun _ hx => smooth_m a.valid _ (core_off a.d hx))
    (fun _ hx => hp.scale _ (core_off a.d hx)) hx (hp.square _ (core_off a.d hx))
    (hp.eikonal _ (core_off a.d hx)) k (eps_pos hz) (eps_sq hz)
  exact congrArg (· / z.1^2) he.symm

lemma bound (k : ℕ) : Cost b L 0 (outerPart M V k) :=
  (H.basic hv k).add ((H.correction_cost hv k).lower (by positivity))

lemma error (k : ℕ) : Cost b L (k+1) (residualOf (outerPart M V k)) := by
  have hh : Cost b L (k+3) (outerPart M V k - bulkPart M V k) := by
    rw [outer_add,add_sub_cancel_left]
    exact H.correction_cost hv k
  have he := (H.basic hv k).perturb (H.bound hv k) H.nonneg H.upper hh
  rw [← sub_add_cancel (residualOf _) (residualOf (bulkPart M V k))]
  exact (he.lower (by linarith)).add (H.bulk_error hv k)

lemma control : BoundedSeries b L (outerPart M V) := by
  intro k
  refine ⟨H.bound hv k,(H.error hv k).lower (by linarith),?_⟩
  rw [outer_add,outer_add,add_sub_add_comm]
  exact ((H.increment hv k).lower (by linarith)).add
    (((H.correction_cost hv (k+1)).lower (by push_cast; linarith)).sub
      ((H.correction_cost hv k).lower (by linarith)))

lemma leading (k : ℕ) :
    Cost b L 3 (outerPart M V k - (fixedField base + firstWall M)) := by
  have hh : Cost b L 3 (bulkPart M V k - bulkPart M V 0) := by
    induction k with
    | zero => rw [sub_self]; exact Cost.zero _ _ _
    | succ k ih =>
      rw [← sub_add_sub_cancel _ (bulkPart M V k)]
      exact ((H.increment hv k).lower (by simp)).add ih
  have he : bulkPart M V 0 = fixedField base + firstWall M := by
    ext
    simp [bulkPart,bulk,partialOuter,innerSum,trunc,RefBuild.value,OuterPath.fiber,hv.first,waveOf,
      wave,pulse,fixedField,firstWall,headTerm,base,mul_assoc]
  rw [← he,outer_add,add_sub_right_comm]
  exact hh.add ((H.correction_cost hv k).lower (by simp))

end Range

end Corner.Lens
