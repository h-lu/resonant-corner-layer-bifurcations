module
public import Resonant.Roam.Individual
public import Resonant.Roam.Recovery

@[expose] public noncomputable section
namespace Corner.Roam
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Outside RefBuild Mobile Shore Sample NormalODE
variable {ι κ X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {x : X} {f : X → Y} {g : Y → Z} {a : ι → X} {F : ι → X → Y}
  {G : ι → Y → Z} {H : ι → X → Z} {w : ι → ℝ} {i j k n : ℕ} {C : ℝ}
open Gauge Lens OuterPath Weave FirstTrace Plumb Physical
variable {q : ι → ℝ} {U : ι → X → ℝ} {B : ι → X → ℝ} {V : ι → Y → ℝ}
variable {N : ℕ} {M : Setup N} {b : ι → Probe M} {L A : ℝ}
    {p : Probe M} {u : Piece N} {v : Normal} {P : Product M v}
    {d : Data N} {y : E N} {s r t h : ℝ} {c : Sample.Path N} {R : Set (E N)}
variable {z n₀ : E N} {D₀ : Set (E N)}
variable {D : Set (E N)}


lemma individual_cut (M : Setup N) (hd : d ∈ M.P.S) : Cut M.χ d.r₀ := by
  have hr : M.r ≤ d.r₀ := by linarith [M.pos,show 8*M.r < d.r₀ from (M.fits _ hd).small]
  exact ⟨M.pos.trans_le hr,M.cut.cut.2.1,M.cut.cut.2.2.1,
    Subset.trans M.cut.cut.2.2.2 (Ioo_subset_Ioo (neg_le_neg hr) hr)⟩

lemma individual_composite (P : Product M v) (hv : Calibrated v)
    (hd : d ∈ M.P.S) (hD : Label d D) :
    Composite v d D (P.U d D) M.χ M.χb M.r := by
  obtain ⟨ha,hb,hc⟩ := Bend.composite P hv
  refine ⟨individual_cut M hd,M.cut.wallCut,(M.fits _ hd).bdry (M.P.compact.1 _ hd),?_,?_,?_⟩
  · intro i j
    obtain ⟨C,hC,hu⟩ := ha i j
    refine ⟨C,hC,?_⟩
    filter_upwards [hu] with h hh y hy r hr
    exact (hh _ hd _ hD y hy r hr).2.1
  · intro i
    obtain ⟨C,hC,hu⟩ := hb i
    refine ⟨C,hC,?_⟩
    filter_upwards [hu] with h hh z hz n hn s hs
    exact (hh _ hd _ hD z hz n hn s hs).1
  intro i
  obtain ⟨C,hC,hu⟩ := hc i
  refine ⟨C,hC,?_⟩
  filter_upwards [hu] with h hh x hx he
  exact (hh _ hd _ hD x hx he).1

lemma common (P : Product M v) (hv : Calibrated v) :
    CommonReferences v M.P.S M.P.Y P.U P.W M.χ M.χb M.r := by
  refine ⟨P.common,fun d hd D hD => ?_,fun a ha e he D F hD hF _ hy hl hq hp =>
    jets_local P.R hv (M.P.compact.1 a ha) (M.P.compact.1 e he) hD hF hy hl hq hp⟩
  have hu := individual_expansion P hv hd hD
  have hb := individual_composite P hv hd hD
  exact ⟨⟨individual_smooth P hd hD,individual_flat P hd hD,individual_weights P hv hd hD,
    ⟨P.W d D,hu⟩,M.χ,M.χb,M.r,hb⟩,hu,hb⟩

lemma bounds (P : Product M v) (hv : Calibrated v) :
    ReferenceBounds v M.P.S M.P.Y P.U P.W M.χ M.χb M.r :=
  ⟨common P hv,Plumb.residual P,Plumb.weights P hv,Plumb.potential P,Gauge.coefficients P.R,
    Reading.expansion P hv,Bend.composite P hv⟩

lemma construct (hv : Calibrated v) (P : Pool N) : Construct v P.S P.Y := by
  obtain ⟨M,rfl⟩ := Setup.choose P
  obtain ⟨T⟩ := Weave.make M hv
  exact ⟨T.U,T.W,M.χ,M.χb,M.r,bounds T hv⟩

lemma moving (hv : Calibrated v) {S : Set (Data N)} (hs : SmoothCompactData S)
    {Y : Directions N} (hy : UniformDirections S Y) : CompactReferences v S Y :=
  (compact_iff hs hv).mpr (construct hv ⟨S,Y,hs,hy⟩)


end Corner.Roam
