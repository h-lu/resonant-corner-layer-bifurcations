module
public import Resonant.ShapePair.Marks
public import Resonant.ShapeGraph.Centers

@[expose] public noncomputable section
namespace Corner.ShapePair
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}
open ShapeStrip GroundBand Rayleigh
variable {B : Block v P} {u : graph S.A} {σ τ : Bool} {γ D : ℝ}
open Rungs ShapeSpeed
open Passage (ix)
variable {A E : ℝ} {Q : Problem S} {R : Resolution Q} {N : ℕ}

lemma Rim.witness (H : Rim (B.levels ρ) h n m a r) (hn : n ≠ 0)
    (hs : S.L.potential = v.lower) (hd : Valid (B.Y ρ) h) :
    PairContour.Witness (B.op S m (ρ,h)) a r (meanLevel (B.levels ρ) h n m) := by
  let b := hd.bound S
  obtain ⟨R⟩ := resolve (b.problem m)
  have he : Marks R (B.levels ρ) h m :=
    marks hs b R (fun k => (B.exact_levels hd).ordered k m)
  exact ⟨_,R,_,_,rfl,H.off hn he,diff hn,H.is_pair hn he,by rw [meanLevel,he,he]⟩

lemma Rim.eventually (J : B.Interval ε) (hq : q ∈ B.box ε)
    (H : Rim (B.levels q.1) q.2 n m a r) :
    ∀ᶠ p in 𝓝 q, Rim (B.levels p.1) p.2 n m a r := by
  have hc (k : ℕ) (s : Bool) : ContinuousAt (fun p : Plane => B.levels p.1 p.2 k m s) q :=
    (J.lip k m s).continuousOn.continuousAt ((B.isOpen_box ε).mem_nhds hq)
  have hb (s : Bool) : ∀ᶠ p in 𝓝 q, |B.levels p.1 p.2 n m s - a| < r :=
    ((hc n s).sub continuousAt_const).abs.eventually (gt_mem_nhds (H.both s))
  filter_upwards [(hc (n-1) true).eventually (gt_mem_nhds H.prev),
    (hc (n+1) false).eventually (lt_mem_nhds H.next),hb false,hb true] with p ht hu hf hg
  exact ⟨ht,hu,by rintro (_|_) <;> assumption⟩

theorem Rim.smooth (J : B.Interval ε) (hq : q ∈ B.box ε)
    (hs : S.L.potential = v.lower) (hr : 0 < r)
    (hn : n ≠ 0) (H : Rim (B.levels q.1) q.2 n m a r) :
    ContDiffAt ℝ ∞ (Function.uncurry (ShapeGraph.mean B.levels n m)) q := by
  apply PairContour.meanAt (a := a) ((J.at_point hq).smooth S m) hr
  filter_upwards [H.eventually J hq,(B.isOpen_box ε).eventually_mem hq] with p hp hp'
  exact hp.witness hn hs (J.regular _ hp'.1 _ hp'.2).toValid

lemma width_pos (ha : 0 < A) (hh : 0 < h) : 0 < width A h := by unfold width; positivity

theorem high_trace (H : ShapeCount.Ready B K S γ C ε) : ShapeGraph.HighTrace K B.levels := by
  filter_upwards [space B (coefficient S γ C) H.ground.pos,Ioo_mem_nhdsGT H.interval.positive]
    with h hs hh ρ hr n m hn hz
  have F := H.point _ hr _ hh
  have G := margin F (hs ρ F.inside n hn)
    ((abs_le.mp (center_cell F hz)).2.trans (by linarith only [H.ground.pos]))
  have hw := width_pos F.coefficient_pos hh.1
  exact Rim.smooth H.interval ⟨H.inside hr,hh⟩ H.ground.potential hw G.pos (G.rim hh.1 hw)

end Corner.ShapePair
