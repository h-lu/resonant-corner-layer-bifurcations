module
public import Resonant.ShapeGraph.Slice

@[expose] public noncomputable section
namespace Corner.ShapeGraph
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Crossing
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {F G : ℝ → Line} {f g : Line} {a b x y h c r s t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
open Centers
variable {K : Set ℝ} {H : Line} {U : ℝ → Levels} {Y : ℝ → Cylinder}
  {W : ℝ → Traveling} {P : Revolution} {σ τ : Bool} {l k d q : ℕ} {z u w : ℝ}
variable {J D : Set ℝ}


theorem waves (hb : ShapeBounds v K Y U W) (he : TorusExpansion v K Y U W)
    (hx : x ∈ K) (hz : betaZero v (Y x) = 0) :
    Waves v (Y x) (U x) (W x) := by
  obtain ⟨r,hr,hr'⟩ := expansion he hx
  obtain ⟨c,hc,C,hC,ε,hε,hl,hu,hs,_,hg,_⟩ := hb {x} isCompact_singleton
    (singleton_subset_iff.mpr hx)
  have nn (h : ℝ) {n m : ℕ} := @near_mono v (Y x) (U x) (min c r) c n m h (min_le_left ..)
  refine ⟨?_,fun _ => hz,min c r,lt_min hc hr,C,hC,ε,hε,fun _ _ _ => 0,
    ?_,?_,?_,?_,weaker hr' (min_le_right ..)⟩
  · filter_upwards [eventually_mem_nhdsWithin,Azimuth.small.eventually (gt_mem_nhds hε)]
      with h hp hh
    exact (hu x rfl h ⟨hp,hh⟩).1.1
  · intro n m σ
    exact section_lip (F := copy U n m σ) (hl n m σ) (mem_singleton x)
  · intro h hh
    obtain ⟨⟨ho,hn,hv⟩,hf⟩ := hu x rfl h hh
    refine ⟨⟨ho,hn,fun n m h₁ => hv n m (nn h h₁)⟩,fun n m h₁ h₂ =>
      ⟨(hf n m (nn h h₁) h₂).1,contDiff_const,fun _ => rfl,fun _ => rfl,fun z => ?_⟩⟩
    simp [hz,avg]
  · filter_upwards [hs x rfl] with h hh n m hn
    exact hh n m (nn h hn)
  intro j hj
  obtain ⟨b,hb,ht⟩ := hg j hj
  exact ⟨b,hb,ht.mono fun h hh n m hn => hh x rfl n m (nn h hn)⟩


end Corner.ShapeGraph
