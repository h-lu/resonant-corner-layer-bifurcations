module
public import Resonant.ShapeRead.Extend

@[expose] public noncomputable section
namespace Corner.ShapeRead
open Set Filter Topology Metric MeasureTheory Meridian Strip Away Mixed
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open ShapeBox (Hub)
open ShapeOrbit (observe)
open Orbit (translate grad action coefficientX coefficientZ localTest)
variable {i j k l m n : ℕ} {x z t : ℝ} {p q : Plane} {f : Wave} {y : Hub} {u : H}
  {W : Plane → Wave} {G : Hub → H} {ι : Type} {R : Regime ι} {b : Bool}
variable {X Y Z V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {a : X} {r : Y} {d : V}
  {F : X × Y → Z} {A : V → X × Y → Z} {g : ι → X × Y → Z}

variable {D : X → Hub → H} {T : ι → Hub → H}

lemma family_enhance (h : ContDiffAt ℝ ∞ (Function.uncurry D) (a,0)) :
    ContDiffAt ℝ ∞ (fun r : X × Hub => enhance (D r.1) r.2) (a,0) := by
  have he : across (0,0) = 0 := across_zero _
  have hs : ContDiffAt ℝ ∞ (fun r : X × Hub × Plane => stretch (D r.1) r.2) (a,0,0) := by
    have ht : ContDiffAt ℝ ∞ (Function.uncurry D) (a,across (0,0)) := by rwa [he]
    exact (factor_smooth.comp contDiff_snd).contDiffAt.smul
      (ht.comp (f := fun r : X × Hub × Plane => (r.1,across r.2)) (a,0,0)
        (contDiffAt_fst.prodMk (across_smooth.comp contDiff_snd).contDiffAt))
  have hu := family_right (A := fun x => stretch (D x)) hs (1,0)
  have hv := family_right (A := fun x => stretch (D x)) hs (0,1)
  have hw := family_right (A := fun x => right (stretch (D x)) (1,0)) hu (0,1)
  exact ((hs.prodMk hv).prodMk (hu.prodMk hw)).comp (f := fun r : X × Hub => (r.1,r.2,0))
    (a,0) (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_const))

lemma enhance_at (h : ContDiffAt ℝ ∞ G 0) : ContDiffAt ℝ ∞ (enhance G) 0 :=
  (family_enhance (D := fun _ : ℝ => G) (a := 0)
    (h.comp (f := Prod.snd) _ contDiffAt_snd)).comp
    (f := fun y : Hub => ((0:ℝ),y)) 0 (contDiffAt_const.prodMk contDiffAt_id)

lemma smooth_path (R : Regime ι) {u : X → Y} (h : ContDiffAt ℝ ∞ u 0) (n : ℕ) :
    Mixed.Path R (fun _ => 0) false n (fun _ => u) :=
  JetPull.compact (isCompact_singleton (x := 0)) (by simpa using h)
    (Eventually.of_forall fun _ => rfl) n

lemma pre_path {u : X → Y} {f : ι → Y → Z} (hu : ContDiffAt ℝ ∞ u 0) (he : u 0 = 0)
    (h : Mixed.Path R (fun _ => 0) b n f) :
    Mixed.Path R (fun _ => 0) b n (fun i x => f i (u x)) := by
  apply JetPull.chain (G := f) _ (smooth_path R hu n)
  rwa [he]

lemma enhance_path (h : Mixed.Path R (fun _ => 0) b (n+2) T) :
    Mixed.Path R (fun _ => 0) b n (fun i => enhance (T i)) := by
  have ht : Mixed.Path R (fun _ => ((0:Hub),(0:Plane))) b (n+2) (fun i => stretch (T i)) :=
    ContourJets.cmul (smooth_path R factor_smooth.contDiffAt _)
      (pre_path across_smooth.contDiffAt (across_zero 0) h)
  have hu := right_path ht (1,0)
  have hv := right_path ht (0,1)
  have hw := right_path hu (0,1)
  exact Run.pre (σ := fun _ => 0) (ContinuousLinearMap.inl ℝ Hub Plane)
    ((ht.down.down.prod hv.down).prod (hu.down.prod hw))

end Corner.ShapeRead
