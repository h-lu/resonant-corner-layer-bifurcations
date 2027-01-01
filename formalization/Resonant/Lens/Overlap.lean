module
public import Resonant.Lens.Leading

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


lemma BoundedSeries.reindex {Y : ℕ → Piece N} (h : BoundedSeries b L Y) (σ : κ → ι) :
    BoundedSeries (b ∘ σ) L Y :=
  fun k => ⟨(h k).1.reindex σ,(h k).2.1.reindex σ,(h k).2.2.reindex σ⟩

lemma BoundedSeries.leading {Y : ℕ → Piece N} (h : BoundedSeries b L Y) (k : ℕ) :
    Cost b L 2 (Y k - Y 0) := by
  induction k with
  | zero => rw [sub_self]; exact Cost.zero _ _ _
  | succ k ih =>
    rw [← sub_add_sub_cancel _ (Y k)]
    exact ((h k).2.2.lower (by simp)).add ih

lemma Range.base_error (h : Range b L) (hv : OuterPath.Built M V) (k : ℕ) :
    Cost b L 1 (outerPart M V k - fixedField base) := by
  have he : Cost b L 1 (bulkPart M V k - fixedField base) := by
    change Cost b L 1 (fixedField base + realPower expo *
      partialSum (realPower expo) (fun j => pickup (V j) (distance M) expo) k - fixedField base)
    rw [add_sub_cancel_left]
    exact (Cost.power b L expo).times
      ((Cost.power b L expo).truncation expo_pos.le (W := fun j => pickup (V j) (distance M) expo)
        (fun j => h.waves (hv.waves j)) k) (by norm_num [expo])
  rw [outer_add,add_sub_right_comm]
  exact he.add ((h.correction_cost hv k).lower (by linarith [(show (0:ℝ) ≤ k by positivity)]))

structure Overlap (b : ι → Probe M) : Prop where
  band : centralBand b
  far : exterior b

namespace Overlap
variable (H : Overlap b)
include H

lemma reindex (σ : κ → ι) : Overlap (b ∘ σ) :=
  ⟨fun _ => H.band _,fun _ => H.far _⟩

lemma lower (i : ι) : M.r ≤ |(b i).a.tube.ρ (b i).x| :=
  ((H.far i).2).trans_eq ((Focus.direct H.band).position i).symm

lemma inner : Focus b 0 :=
  ⟨H.band,le_rfl,Resolves.away le_rfl ⟨M.r,M.pos,H.lower⟩⟩

lemma wall_gap (i : ι) : M.r < bdryDist (b i).d (b i).x := by
  have hg := (M.fits _ (b i).spot.member).gap (b i).x
  have hs : surfDist (b i).d (b i).x ≤ (b i).d.r₀ := (H.band i).2
  change (b i).d.r₀ + 8*M.r ≤ surfDist (b i).d (b i).x + bdryDist (b i).d (b i).x at hg
  linarith [M.pos]

lemma outer : Range b 0 := Range.away H.far (fun i => (H.wall_gap i).le)

lemma signed_germ {σ : ℝ} (hσ : Side σ)
    (hs : ∀ i, 0 < σ*(b i).a.tube.ρ (b i).x) : Same b (fixedField base) (signedMean σ) := by
  intro i
  let p := b i
  let T := p.c.base.tube
  have ht : p.x ∈ region T := H.inner.tube i
  have hh : ContinuousAt (fun z => σ*T.ρ z) p.x :=
    continuousAt_const.mul (coord_smooth T _ ht).continuousAt
  filter_upwards [(continuousAt_snd.snd : ContinuousAt (fun z : Box N => z.2.2) p.loc).eventually
    (((region_open _).eventually_mem ht).and (hh.eventually (Ioi_mem_nhds (hs i))))] with z hz
  exact (side_mean_eq (T := (p.c.run z.2.1).tube) (p.c.run z.2.1).valid hz.1 hσ
    (le_of_lt hz.2)).symm

lemma first (hv : Calibrated v) (R : Whorl.Branches M.P v) :
    Cost b 0 1 (innerPart R 0 - fixedField base) := by
  have ht (i : ι) : 0 < -1*(b i).a.tube.ρ (b i).x ∨ 0 < 1*(b i).a.tube.ρ (b i).x := by
    simpa [neg_one_mul] using lt_or_gt_of_ne (abs_pos.mp (M.pos.trans_le (H.lower i)))
  refine Cost.split ht ?_ ?_
  · have h := H.reindex (Subtype.val (p := fun i => 0 < -1*(b i).a.tube.ρ (b i).x))
    exact (h.inner.leading hv R (.inl rfl) (fun i => i.property.le)).congr
      ((Same.refl _ _).sub (h.signed_germ (.inl rfl) (fun i => i.property)))
  have h := H.reindex (Subtype.val (p := fun i => 0 < 1*(b i).a.tube.ρ (b i).x))
  exact (h.inner.leading hv R (.inr rfl) (fun i => i.property.le)).congr
    ((Same.refl _ _).sub (h.signed_germ (.inr rfl) (fun i => i.property)))

lemma base_error (hv : Calibrated v) (R : Whorl.Branches M.P v) (k : ℕ) :
    Cost b 0 1 (innerPart R k - fixedField base) := by
  rw [← sub_add_sub_cancel _ (innerPart R 0)]
  exact (((H.inner.control R hv).leading k).lower (by norm_num)).add (H.first hv R)

end Overlap

end Corner.Lens
