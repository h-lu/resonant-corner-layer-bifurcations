module
public import Resonant.RealBounds.Graph

@[expose] public noncomputable section
namespace Corner.RealBounds
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne Mixed Turning
variable {ι : Type} {R : Regime ι} {σ x : ι → ℝ} {I : ι → ℕ} {n k : ℕ}
  {N : ℕ} {B : Base N} {U : Family N} {D : Set (E N)} {v : Normal}
  {H : ℕ → ℝ} {J : ℕ → ℕ} {p c K T L A₀ β q : ℝ} {F : ι → Family N} {W : ι → FieldsW N}
  {Φ : ℕ → Family N} {Ψ : ℕ → FieldsW N} {ξ : ι → E N}


variable {i : ι} {h t a : ℝ} {j : ℕ} {V : Family N} {P : FieldsW N}

structure JointAt (B : Base N) (U : Family N) (j : ℕ) (h t : ℝ) : Prop where
  ref : At B U (timeH h t)
  mode : ContDiffAt ℝ ∞ (fun z => vector B U j (timeH h z)) t
  op : ContDiffAt ℝ ∞ (fun z => RankOne.op B U j (timeH h z)) t
  err : ContDiffAt ℝ ∞ (fun z => RankOne.err B U (timeH h z)) t
  coeff : ContDiffAt ℝ ∞ (fun z => timeH h z ^ 2 • potential B U (timeH h z)) t

lemma joint_events (h : FrameBounds B U R σ I L A₀) :
    ∀ᶠ i in R.l, JointAt B U (I i) (R.h i) (σ i) := by
  filter_upwards [h.frames,(h.vec 0 0).reg,(h.right 0).reg,
    (flat_error h.reg h.flat h.time 0 0).reg,
    ((h.pot 0 0).smul ((Run.clock h.time 0).pow 2)).reg] with i hi hv ho he hp
  exact ⟨hi.margin.reg,hv,ho,he,hp⟩

lemma JointAt.graph (hs : JointAt B U j h t) (hg : GraphPoint B U j h ((h^K)^4) V P t a) :
    ContDiffAt ℝ ∞ (fun z : ℝ × ℝ =>
      profile B U j (timeH h z.1) ((h^K)^4) z.2 - z.2 • vector B U j (timeH h z.1)) (t,a) := by
  have hv := hs.mode.comp (f := Prod.fst) (t,a) contDiffAt_fst
  exact (wave_smooth (y := (t,a)) (s := (h^K)^4) (A := fun z : ℝ × ℝ => RankOne.op B U j (timeH h z.1))
    (v' := fun z => vector B U j (timeH h z.1)) (e := fun z => RankOne.err B U (timeH h z.1))
    (f := Prod.snd) hg.good (hs.op.comp (f := Prod.fst) (t,a) contDiffAt_fst) hv
    (hs.err.comp (f := Prod.fst) (t,a) contDiffAt_fst) contDiffAt_snd).sub (contDiffAt_snd.smul hv)

def coeff (B : Base N) (U : Family N) (h : ℝ) (z : ℝ × E N) :=
  Corner.Z B.d U (timeH h z.1) z.2

def errorField (B : Base N) (U : Family N) (h : ℝ) (z : ℝ × E N) :=
  residual B.d U (timeH h z.1) z.2

def correct (V : Family N) (P : FieldsW N) (h : ℝ) (z : (ℝ × ℝ) × E N) :=
  (field P h z.1.1 z.1.2 - z.1.2 • V z.1.1) z.2

structure Panel (B : Base N) (U : Family N) (j : ℕ)
    (h K T p : ℝ) (V : Family N) (P : FieldsW N) : Prop where
  joint : ∀ t ∈ timeBox h p, JointAt B U j h t
  graph : ∀ z ∈ rect h p T, GraphPoint B U j h ((h^K)^4) V P z.1 z.2

namespace Panel
variable (s : Panel B U (I i) (R.h i) K T p (F i) (W i))
include s

lemma coeff_rep : JointRep B (timeBox (R.h i) p) (coeff B U (R.h i)) (physZ B U R i) := by
  intro t ht
  have h := s.joint _ ht
  refine ⟨h.coeff,fun z hz => ⟨?_,coeff_real (R := R) (i := i) h.ref ⟨z,hz⟩⟩⟩
  have hh := (time_smooth (R.h i)).contDiffAt.comp (t,z) contDiffAt_fst
  have hu := (h.ref.smooth _ hz).comp (f := fun y : ℝ × E N => (timeH (R.h i) y.1,y.2))
    (t,z) (hh.prodMk contDiffAt_snd)
  have hp := (B.ok.mean_smooth _ hz).comp (t,z) contDiffAt_snd
  exact (contDiffAt_const.mul (hu.sub hp)).div hh h.ref.pos.ne'

lemma error_rep : JointRep B (timeBox (R.h i) p) (errorField B U (R.h i)) (timeErr B U R i) := by
  intro t ht
  have h := s.joint _ ht
  refine ⟨h.err,fun z hz => ⟨?_,res_real h.ref ⟨z,hz⟩⟩⟩
  exact (residual_joint h.ref hz).comp (f := fun y : ℝ × E N => (timeH (R.h i) y.1,y.2))
    (t,z) (((time_smooth _).contDiffAt.comp _ contDiffAt_fst).prodMk contDiffAt_snd)

lemma mode_rep (hh : 0 < R.h i) : JointRep B (timeBox (R.h i) p) (Function.uncurry (F i)) (mode B U R I i) := by
  intro t ht
  have hx : (0:ℝ) ∈ timeBox (R.h i) T :=
    abs_le.mp (abs_zero.le.trans (Real.rpow_nonneg hh.le T))
  have h := s.graph (t,0) ⟨ht,hx⟩
  exact ⟨(s.joint _ ht).mode,fun z hz => ⟨h.joint _ hz,h.vec ⟨z,hz⟩⟩⟩

lemma correction_rep : JointRep B (rect (R.h i) p T)
    (correct (F i) (W i) (R.h i)) (alongZ B U R I K i) := by
  intro y hy
  have h := s.graph _ hy
  exact ⟨(s.joint _ hy.1).graph h,fun z hz =>
    ⟨(h.smoothZ hz).1,(h.rep.sub (h.vec.smul _)) ⟨z,hz⟩⟩⟩

end Panel

end Corner.RealBounds
