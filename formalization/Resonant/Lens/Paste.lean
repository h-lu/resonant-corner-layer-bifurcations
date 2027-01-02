module
public import Resonant.Lens.Gain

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


def blendField (M : Setup N) : Slow N ℝ := fun a => Shore.blend M.cut a.tube

def pasted (R : Whorl.Branches M.P v) (V : OuterPath.Sequence N) (k : ℕ) : Piece N :=
  outerPart M V k + fixedField (blendField M)*(innerPart R k - outerPart M V k)

lemma centralBand.blend (h : centralBand b) : Cost b 0 0 (fixedField (blendField M)) := by
  have ht := ((Focus.direct h).signed.post M.cut.switch.reg)
  refine (Cost.slow (b := b) ht le_rfl).congr fun i => ?_
  exact (continuousAt_snd.snd : ContinuousAt (fun z : Box N => z.2.2) (b i).loc).eventually
    (blend_eq M.cut ((Focus.direct h).tube i))

lemma close_germ (h : ∀ i, surfDist (b i).d (b i).x ≤ M.r) :
    Same b (pasted R V k) (innerPart R k) := by
  intro i
  have he := blend_one (M.fits _ (b i).spot.member) (b i).c.base.tube (h i)
  filter_upwards [(continuousAt_snd.snd : ContinuousAt (fun z : Box N => z.2.2)
    (b i).loc).eventually he] with z hz
  have hh : (b i).read (fixedField (blendField M)) z = 1 := hz
  change (b i).read (outerPart M V k) z + (b i).read (fixedField (blendField M)) z *
    ((b i).read (innerPart R k) z - (b i).read (outerPart M V k) z) = _
  rw [hh,one_mul,add_sub_cancel]

lemma far_germ (h : ∀ i, 4*M.r ≤ surfDist (b i).d (b i).x) :
    Same b (pasted R V k) (outerPart M V k) := by
  intro i
  have he := blend_zero M.cut (b i).c.base.tube (h i)
  filter_upwards [(continuousAt_snd.snd : ContinuousAt (fun z : Box N => z.2.2)
    (b i).loc).eventually he] with z hz
  have hh : (b i).read (fixedField (blendField M)) z = 0 := hz
  change (b i).read (outerPart M V k) z + (b i).read (fixedField (blendField M)) z *
    ((b i).read (innerPart R k) z - (b i).read (outerPart M V k) z) = _
  rw [hh,zero_mul,add_zero]

namespace Overlap
variable (H : Overlap b) (hv : Calibrated v) (R : Whorl.Branches M.P v) (hV : OuterPath.Built M V)
include H hv hV

lemma improved (k : ℕ) : Cost b 0 (k+2) (innerPart R k - outerPart M V k) := by
  have hh := H.matching hv R hV (k+1)
  rw [Nat.cast_add,Nat.cast_one,show (k:ℝ)+1+1 = k+2 by ring] at hh
  have he := hh.sub ((H.inner.increment R k).sub (H.outer.control hV k).2.2)
  convert he using 1
  abel

lemma past_outer (k : ℕ) : Cost b 0 (k+2) (pasted R V k - outerPart M V k) := by
  rw [pasted,add_sub_cancel_left]
  exact H.band.blend.times (H.improved hv R hV k) (by simp)

lemma past_inner (k : ℕ) : Cost b 0 (k+2) (pasted R V k - innerPart R k) := by
  rw [← sub_sub_sub_cancel_right _ _ (outerPart M V k)]
  exact (H.past_outer hv R hV k).sub (H.improved hv R hV k)
end Overlap

end Corner.Lens
