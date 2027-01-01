module
public import Resonant.ShapeRead.Functional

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

def right (F : X × Y → Z) (v : Y) (w : X × Y) :=
  fderiv ℝ (fun y => F (w.1,y)) w.2 v

lemma right_at (h : ContDiffAt ℝ ∞ F (a,r)) (v : Y) :
    ContDiffAt ℝ ∞ (right F v) (a,r) := by
  have ht : ContDiffAt ℝ ∞ (fun q : (X × Y) × Y => F (q.1.1,q.2)) ((a,r),r) :=
    h.comp (f := fun q : (X × Y) × Y => (q.1.1,q.2)) ((a,r),r) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  refine (ContDiffAt.fderiv (f := fun q : X × Y => fun y => F (q.1,y))
    ht contDiffAt_snd (m := ∞) (by simp)).clm_apply contDiffAt_const

lemma family_right (h : ContDiffAt ℝ ∞ (Function.uncurry A) (d,a,r)) (v : Y) :
    ContDiffAt ℝ ∞ (fun q : V × X × Y => right (A q.1) v q.2) (d,a,r) := by
  have ht : ContDiffAt ℝ ∞ (fun q : (V × X × Y) × Y => A q.1.1 (q.1.2.1,q.2))
      ((d,a,r),r) :=
    h.comp (f := fun q : (V × X × Y) × Y => (q.1.1,q.1.2.1,q.2)) ((d,a,r),r)
      (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.fst.prodMk contDiffAt_snd))
  refine (ContDiffAt.fderiv (f := fun q : V × X × Y => fun y => A q.1 (q.2.1,y))
    ht contDiffAt_snd.snd (m := ∞) (by simp)).clm_apply contDiffAt_const

lemma right_path (h : Mixed.Path R (fun _ => (a,r)) b (n+1) g) (v : Y) :
    Mixed.Path R (fun _ => (a,r)) b n (fun i => right (g i) v) := by
  apply (h.next (Cost.const R ((0:X),v))).congr
  filter_upwards [h.reg] with i hi
  filter_upwards [Mixed.nearby hi] with p hp
  have ht := hp.hasFDerivAt.comp p.2
    ((hasFDerivAt_const (𝕜 := ℝ) p.1 p.2).prodMk (hasFDerivAt_id p.2))
  exact DFunLike.congr_fun ht.fderiv v

end Corner.ShapeRead
