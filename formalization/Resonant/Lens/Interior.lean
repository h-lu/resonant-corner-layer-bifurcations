module
public import Resonant.Lens.Truncate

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


def residualOf (f : Piece N) : Piece N := fun a D => residual a.d (f a D)

def BoundedSeries (b : ι → Probe M) (L : ℝ) (Y : ℕ → Piece N) :=
  ∀ k, Cost b L 0 (Y k) ∧ Cost b L (k-1) (residualOf (Y k)) ∧
    Cost b L (k+2) (Y (k+1) - Y k)

def innerPart (R : Whorl.Branches M.P v) (k : ℕ) : Piece N :=
  fun a D => inside a.d a.tube.ρ (R.layer a D) k

def innerRest (R : Whorl.Branches M.P v) (k : ℕ) : Piece N :=
  fun a D => leftover a.d a.tube.ρ (R.layer a D) k

namespace Focus
variable (H : Focus b L) (R : Whorl.Branches M.P v)
include H

lemma rest (k : ℕ) : Cost b L (-2) (innerRest R k) := by
  have ht := (Cost.step b L).higher zero_le_one (H.samples R) k
  have hm := H.middle R k
  have hs : Cost b L 0 (fun a _ _ x => initial (Lap a.d.p x) k) := by
    unfold initial
    split_ifs
    · exact Cost.slow (lap_seen _) H.nonneg
    exact Cost.zero _ _ _
  have hd : Cost b L (-1) (fun a D h x =>
      delay (horizontalSeq (R.layer a D) x (a.tube.ρ x/h)) k) := by
    unfold delay
    split_ifs
    · exact Cost.zero _ _ _
    exact H.horizontal R _
  exact (((ht.lower (B := -2) (by norm_num)).sub ((hm.add hs).lower (by norm_num))).sub
    (hd.lower (by norm_num))).sub ((Cost.step b L).times (H.horizontal R k) (by norm_num))

lemma defect (hv : Calibrated v) (k : ℕ) :
    Cost b L (k-1) (residualOf (innerPart R k)) := by
  refine ((Cost.nat b L (k+1)).times (H.rest R k) (by push_cast; linarith)).congr fun i => ?_
  have he : ∀ᶠ z in 𝓝 (b i).loc, 0 < z.1 ∧ z.2.2 ∈ region (b i).c.base.tube :=
    ((continuousAt_fst : ContinuousAt Prod.fst (b i).loc).eventually (Ioi_mem_nhds (b i).pos)).and
      (continuousAt_snd.snd.eventually ((region_open _).eventually_mem (H.tube i)))
  filter_upwards [he] with z hz
  let a := (b i).c.run z.2.1
  exact (R.tube hv a (D := (b i).D) (b i).label).eq_residual a.valid hz.2 hz.1 k

lemma basic (k : ℕ) : Cost b L 0 (innerPart R k) :=
  (Cost.slow (b := b) (mean_seen _) H.nonneg).add
    ((Cost.step b L).times ((Cost.step b L).truncation zero_le_one (H.samples R) k) (by norm_num))

lemma increment (k : ℕ) :
    Cost b L (k+2) (innerPart R (k+1) - innerPart R k) := by
  have h := (Cost.step b L).stepDiff (W := sampled R) (k := k) (H.remaining R k)
  rw [one_mul,add_zero] at h
  refine h.congr fun _ => .of_forall fun _ => ?_
  simp only [Probe.read,innerPart,inside,Pi.sub_apply,add_sub_add_left_eq_sub]
  rfl

lemma control (hv : Calibrated v) : BoundedSeries b L (innerPart R) :=
  fun k => ⟨H.basic R k,H.defect R hv k,H.increment R k⟩
end Focus

end Corner.Lens
