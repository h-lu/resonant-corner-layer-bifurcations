module
public import Resonant.Lens.Faces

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
variable {σ τ : ℝ} {U : Line} {P : Pool N} {D : Set (E N)} {n : ℤ}


def signedMean (σ : ℝ) : Piece N :=
  fun a _ _ => sideMean a.d a.tube σ

def scannedFace (v : Normal) (σ : ℝ) : Piece N :=
  fun a D h x => face v σ D a x (a.tube.ρ x/h)

namespace Focus
variable (H : Focus b L) (hv : Calibrated v) (R : Whorl.Branches M.P v)
include H
lemma position (i : ι) : |(b i).a.tube.ρ (b i).x| = surfDist (b i).d (b i).x :=
  ((b i).c.base.tube.local_info _ (H.tube i)).2.2.2.2.2.1

include hv
lemma face_bound (hσ : Side σ) : Cost b L 0 (scannedFace v σ) := by
  let T := fun i => Sample.along (face v σ (b i).D) (b i).c
  let Z := fun i => (b i).motion L
  let U := fun i => (b i).view L (fast Sample.signed 1)
  have hg : Growth (fun i => Z i 0) 0 T := by
    simp only [Z,Probe.motion_zero]
    exact face_growth hv hσ (b := fun i => (b i).spot) (D := fun i => (b i).D)
      (fun i => (b i).label) H.band _
  have he : Extends (fun i => Z i 0) T := fun i =>
    ⟨univ ×ˢ region (b i).c.base.tube,isOpen_univ.prod (region_open _),
      by simp only [Z,Probe.motion_zero]; exact ⟨mem_univ _,H.tube i⟩,
      face_joint M.P hv hσ (b i).label⟩
  have ht := hg.sample (F := Z) (y := fun _ => 0) (G := U) he (motion_tame b H.nonneg)
    (H.resolves.fast_tame H.nonneg H.signed (fun _ _ => rfl))
  refine (ht.change (v := fun i => (b i).h^(0:ℝ)) (fun _ => by simp [br])).congr ?_
  intro i
  exact .of_forall fun z => by simp [U,T,Z,Probe.view,Probe.move,Probe.read,
    Sample.along,fast,Sample.signed,scannedFace]

lemma leading (hσ : Side σ) (hs : ∀ i, 0 ≤ σ*(b i).a.tube.ρ (b i).x) :
    Cost b L 1 (innerPart R 0 - signedMean σ) := by
  refine ((Cost.step b L).times (H.face_bound hv hσ) (by simp : (1:ℝ) ≤ 1+0)).congr fun i => ?_
  let p := b i
  let T := p.c.base.tube
  have ht : p.x ∈ region T := H.tube i
  have hr := (coord_smooth T _ ht).continuousAt
  have hu := ((RefBuild.scale_pos p.c.base.valid T).1 _ ht).continuousAt
  have hp : ContinuousAt (fun z : Box N =>
      σ * (cubeScale T z.2.2 * (T.ρ z.2.2 / z.1))) p.loc :=
    continuousAt_const.mul ((hu.comp (f := fun z : Box N => z.2.2) (x := p.loc) continuousAt_snd.snd).mul
      ((hr.comp (f := fun z : Box N => z.2.2) (x := p.loc) continuousAt_snd.snd).div continuousAt_fst p.pos.ne'))
  have hh : -1 < σ * (cubeScale T p.x * (T.ρ p.x / p.h)) := by
    rw [mul_left_comm,← mul_div_assoc]
    exact neg_one_lt_zero.trans_le (mul_nonneg ((RefBuild.scale_pos p.c.base.valid T).2 _ ht).le
      (div_nonneg (hs i) p.pos.le))
  filter_upwards [hp.eventually (lt_mem_nhds hh),
    (continuousAt_snd.snd : ContinuousAt (fun z : Box N => z.2.2) p.loc).eventually
      ((region_open T).eventually_mem ht),
    (continuousAt_fst : ContinuousAt Prod.fst p.loc).eventually (Ioi_mem_nhds p.pos)]
    with z hz hx hs
  let a := p.c.run z.2.1
  have he := face_eq (a := a) (x := z.2.2) (s := T.ρ z.2.2/z.1) (σ := σ)
    hv R (D := p.D) p.label hx (le_of_lt hz)
  change inside a.d T.ρ (R.layer a p.D) 0 z.1 z.2.2 - sideMean a.d a.tube σ z.2.2 =
    z.1 * face v σ p.D a z.2.2 (T.ρ z.2.2/z.1)
  simp only [he,sideMean,inside,innerSum,trunc,RefBuild.value,zero_add,Finset.sum_range_one,
    pow_zero,one_mul,show a.tube.ρ = T.ρ from rfl]
  have : 0 < z.1 := hs
  field_simp
  ring

end Focus

end Corner.Lens
