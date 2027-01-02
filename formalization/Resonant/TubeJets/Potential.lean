module
public import Resonant.TubeJets.Reference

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


theorem model (hv : Calibrated v) (hm : ModelSmooth M) (hd : Geometry d) (hD : Label d D)
    (ht : Label d T) (hr : Reference v d T V) (hp : JetPull.Panel d D g M.a)
    (hs : Summed v M d T V (Function.curry g)) (R : Regime ι) :
    Controlled R (fun i => pot M (R.h i)) := by
  intro u hu n
  let w := fun i => slice (u i)
  have hw : JetPull.Tube R w := hu.mono fun _ hi => in_box hi
  have he := reference hv hd hD ht hr hp hw n
  have hg : Path R w false n (fun i => error M d V g (R.h i)) :=
    Run.of_iterated (((lift_smooth hm hw).and he.reg).mono fun i hi => hi.1.sub hi.2)
      (fun k _ => error_cost hs hw k)
  have hf : Path R w false n (fun i => liftPot M (R.h i)) := by
    refine (hg.add he).congr ?_
    exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => by
      simp only [error,Pi.sub_apply,sub_add_cancel]
  exact Run.pre slice hf

lemma panel (hm : PlaneModel v d₁ D₁ M) :
    JetPull.Panel d₁ D₁ (fun q => M.γ q.1) M.a := by
  have hf := Strip.frame hm.1
  refine ⟨hf.ga.comp contDiff_fst,⟨fun _ => hf.gp,fun _ _ => rfl⟩,
    fun q => ?_,hf.sm,hf.per⟩
  rw [← hm.2.2.2.1]
  exact Set.mem_range_self _

theorem plane (hv : Calibrated v) (hd : Geometry d₁) (hD : Label d₁ D₁)
    (hm : PlaneModel v d₁ D₁ M) (R : Regime ι) :
    Controlled R (fun i => pot M (R.h i)) := by
  have hall : Label d₁ d₁.surface := ⟨Subset.rfl,fun _ _ => connectedComponentIn_subset _ _⟩
  obtain ⟨U,hu⟩ := RefBuild.single_reference hv hd hall
  exact model hv hm.1 hd hD hall hu (panel hm) (hm.2.2.2.2.2 _ hall hD.1 U hu) R


end Corner.TubeJets
