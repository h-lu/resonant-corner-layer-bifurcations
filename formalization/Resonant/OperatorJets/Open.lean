module
public import Resonant.OperatorJets.Calculus

@[expose] public noncomputable section
namespace Corner.OperatorJets
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Away Mixed JetPull
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 500000
variable {ι X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {x : X} {R : Regime ι} {a : ι → X} {F : ι → X → Y} {n k : ℕ} {b : Bool}
  {f g d : ι → X → ℝ} {ξ : ι → X → ℂ} {S : Scale} {T : ι → X → Op S}
open Orbit Strip ContourJets
open scoped BoundedContinuousFunction
variable {q : Strip.Plane} {p : ι → Strip.Plane} {U : ι → X → Strip.Plane → ℝ}
  {I : Set ℝ} {A ρ h r : ℝ} {t : Param} {i j : Axis} {m : ℕ}
  {v : Normal} {P : Revolution} {B : ShapeStrip.Block v P}
variable {D : ι → X → Strip.Plane} {W : ι → X → Param} {w : X → Param} {l : X → Strip.Plane}
  {M : ι → ℕ} {G : ι → X → (Strip.Plane → ℝ)}

variable [FiniteDimensional ℝ X]

def shifted (B : ShapeStrip.Block v P) (S : Scale) (i j : Axis)
    (l : X → Strip.Plane) (w : X → Param) (x : X) (p : Strip.Plane) :=
  Strip.correction S (B.Y (l x).1) (l x).2 i j ((w x).1+p)

omit [FiniteDimensional ℝ X] in
lemma local_field (hd : B.OpenAt (l x).1 (l x).2)
    (hl : ContourJets.Regular l x) (hw : ContourJets.Regular w x) (S : Scale) (i j : Axis) :
    Local (shifted B S i j l w) x :=
  local_translate (G := fun q => Strip.correction S (B.Y q.1) q.2 i j) (e := fun x => (w x).1)
    ⟨_,hd.local_field S i j⟩ hl (hw.mono fun _ hi => hi.fst)

lemma patch (hd : B.OpenAt (l x).1 (l x).2) (hl : ContourJets.Regular l x)
    (hw : ContourJets.Regular w x) (S : Scale) :
    ContDiffAt ℝ ∞ (fun y => rotatePatch S (B.Y (l y).1) (l y).2 (w y)) x := by
  apply ContDiffAt.sum
  intro i _
  apply ContDiffAt.sum
  intro j _
  exact composeAt (((smooth_adjoint S).comp (smooth_slot S i)).contDiffAt.comp x hw.self_of_nhds)
    (composeAt (smooth (local_field hd hl hw S i j))
      ((smooth_slot S j).contDiffAt.comp x hw.self_of_nhds))

def moved (B : ShapeStrip.Block v P) (S : Scale) (m : ℕ) (l : X → Strip.Plane)
    (w : X → Param) (x : X) := PairOrbit.rotate S (B.Y (l x).1) (l x).2 m (w x)

lemma movedAt (hd : B.OpenAt (l x).1 (l x).2)
    (hl : ContourJets.Regular l x) (hw : ContourJets.Regular w x) (S : Scale) (m : ℕ) :
    ContDiffAt ℝ ∞ (moved B S m l w) x := by
  have ht := hl.self_of_nhds
  have hu := hw.self_of_nhds
  have hc := Complex.ofRealCLM.contDiff.contDiffAt.comp x ((ht.snd.mul ht.fst).pow 2)
  have hm := Complex.ofRealCLM.contDiff.contDiffAt.comp x
    ((ht.snd.mul (contDiffAt_const (c := (m:ℝ)))).pow 2)
  have hz := ((smooth_square S).comp (smooth_axial S)).contDiffAt.comp x hu
  have he := PairContour.smulAt hc (Strip.square (Meridian.X S.A))
  have hb := (smooth_mass S).contDiffAt.comp x hu
  exact (((hz.add he).add hb).add (patch hd hl hw S)).add
    (PairContour.smulAt hm (Meridian.base S))

lemma moved_regular (hd : B.OpenAt (l x).1 (l x).2)
    (hl : ContourJets.Regular l x) (hw : ContourJets.Regular w x) (S : Scale) (m : ℕ) :
    ContourJets.Regular (moved B S m l w) x := by
  filter_upwards [hl.self_of_nhds.continuousAt.eventually (eventually_eventually_nhds.mpr hd),
    eventually_eventually_nhds.mpr hl,eventually_eventually_nhds.mpr hw] with y hy hl hw
  exact movedAt hy hl hw S m

end Corner.OperatorJets
