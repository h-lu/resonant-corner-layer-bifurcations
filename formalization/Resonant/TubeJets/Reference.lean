module
public import Resonant.TubeJets.Geometry

@[expose] public noncomputable section
namespace Corner.TubeJets
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open Away Mixed
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {v : Normal} {M : Cylinder} {P Q : Strip.Field} {p q : Plane}
  {ι : Type} {R : Regime ι} {u : ι → Plane} {F G : ι → Strip.Field} {I J : Axis}
  {h z x a b : ℝ} {n k : ℕ} {d₁ : Data 2} {D₁ : Set (Corner.E 2)} {U : Family 2}
variable {N : ℕ} {d : Data N} {D T : Set (Corner.E N)} {V : Family N}
  {g : JetPull.Angles → Corner.E N} {w : ι → JetPull.Slot}


def freeze : JetPull.Slot →L[ℝ] JetPull.Space :=
  (0 : JetPull.Slot →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ _)

def slice : Plane →L[ℝ] JetPull.Slot :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (0 : Plane →L[ℝ] ℝ))

lemma reference (hv : Calibrated v) (hd : Geometry d) (hD : Label d D)
    (ht : Label d T) (hr : Reference v d T V) (hp : JetPull.Panel d D g M.a)
    (hw : JetPull.Tube R w) (n : ℕ) :
    Path R w false n (fun i => JetPull.observed d V g M.a (R.h i)) := by
  have he := hp.controlled hv hd hD ht hr hw _ (JetPull.Near.self R _) n
  refine (Run.pre (σ := w) freeze (f := JetPull.field d V g M.a R) he).congr ?_
  exact Eventually.of_forall fun i => Eventually.of_forall fun p => by
    have h := JetPull.observed_field d V g M.a R i 0 p
    simp only [timeH,Real.exp_zero,mul_one] at h
    exact h

def liftPot (M : Cylinder) (h : ℝ) (p : JetPull.Slot) := M.potential h p.1 p.2.1
def error (M : Cylinder) (d : Data N) (V : Family N) (g : JetPull.Angles → Corner.E N)
    (h : ℝ) := liftPot M h - JetPull.observed d V g M.a h

lemma error_cost (hs : Summed v M d T V (Function.curry g)) (hw : JetPull.Tube R w)
    (k : ℕ) : Cost R false
    (fun i => iteratedFDeriv ℝ k (error M d V g (R.h i)) (w i)) := by
  obtain ⟨C,hC,hb⟩ := hs.2 k 0 1 one_pos
  apply Cost.of_le ((Rate.const R hC.le).prod (Rate.power R 1)
    (R.pos.mono fun _ h => Real.rpow_nonneg h.le _))
  filter_upwards [hw,R.down.eventually hb] with i hi he
  have ht := he _ hi (w i).2.1 (w i).2.2
  simpa only [logD,iteratedDeriv_zero,Real.exp_zero,mul_one,Function.curry_apply,
    error,liftPot,Pi.sub_def,JetPull.observed] using ht

lemma lift_smooth (hm : ModelSmooth M) (hw : JetPull.Tube R w) :
    ∀ᶠ i in R.l, ContDiffAt ℝ ∞ (liftPot M (R.h i)) (w i) := by
  filter_upwards [hw,R.down.eventually (Strip.valid hm)] with i hi he
  exact (he.potDiff ((w i).1,(w i).2.1) hi).comp (w i)
    (contDiffAt_fst.prodMk (contDiffAt_fst.comp _ contDiffAt_snd))


end Corner.TubeJets
