module
public import Resonant.ShapeRead.Uniform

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
variable {V U : Plane → Wave} {c C D : ℝ} {α : ℂ}

lemma Valid.add (hf : Valid W) (hg : Valid V) : Valid (W+V) := by
  refine ⟨(hf.smooth.add hg.smooth).congr_of_eventuallyEq ?_,?_⟩
  · filter_upwards [hf.rapid,hg.rapid] with y hy hz
    exact ShapeOrbit.spin_add hy hz _
  filter_upwards [hf.rapid,hg.rapid] with y hy hz
  exact add_rapid hy hz

lemma Valid.smul (hf : Valid W) (α : ℂ) : Valid (α • W) := by
  refine ⟨((show ContDiffAt ℝ ∞ (fun _ : Hub => α) 0 from contDiffAt_const).smul hf.smooth).congr_of_eventuallyEq ?_,?_⟩
  · filter_upwards [hf.rapid] with y hy
    exact ShapeOrbit.spin_smul hy _ _
  filter_upwards [hf.rapid] with y hy
  exact smul_rapid hy _

lemma Valid.congr (hf : Valid W) (he : W =ᶠ[𝓝 0] V) : Valid V := by
  have ht : ∀ᶠ y : Hub in 𝓝 0, W y.1 = V y.1 :=
    (continuous_fst.tendsto (0:Hub)).eventually he
  refine ⟨hf.smooth.congr_of_eventuallyEq ?_,?_⟩
  · filter_upwards [ht] with y hy
    rw [observe,observe,hy]
  filter_upwards [ht,hf.rapid] with y hy hg
  rwa [← hy]

lemma wave_congr (he : W =ᶠ[𝓝 0] V) (k l : ℕ) : wave W k l = wave V k l := by
  funext z x
  apply EventuallyEq.iteratedDeriv_eq
  have ht : ContinuousAt (fun t : ℝ => (t,(0:ℝ))) 0 := continuousAt_id.prodMk continuousAt_const
  filter_upwards [ht.eventually (eventually_eventually_nhds.mpr he)] with t ht
  apply EventuallyEq.iteratedDeriv_eq
  have hu : ContinuousAt (fun u : ℝ => (t,u)) 0 := continuousAt_const.prodMk continuousAt_id
  filter_upwards [hu.eventually ht] with u hu
  rw [hu]

lemma Valid.wave_smul (hf : Valid W) (α : ℂ) (k l : ℕ) :
    wave (α • W) k l = α • wave W k l := by
  funext z x
  have hh := twice ((hf.smul α).sample_at (z,x)) (hf.sample_at (z,x))
    (ContinuousLinearMap.id ℝ ℂ) (scale α) EventuallyEq.rfl k l
  simpa only [Function.comp_apply,sectionD,sample,Prod.fst_zero,Prod.snd_zero,add_zero,
    ContinuousLinearMap.id_apply,scale,smul_apply,wave,Pi.smul_apply] using hh.eq_of_nhds

lemma Valid.wave_at (hf : Valid W) (k l : ℕ) (p : Plane) :
    ContDiffAt ℝ ∞ (Function.uncurry (wave W k l)) p := by
  have ht : ContDiffAt ℝ ∞ (fun q => Function.uncurry (wave W k l) (p+q)) (p-p) := by
    rw [sub_self]; exact hf.offset p k l
  simpa [Function.comp_def] using ht.comp (f := fun q => q-p) p
    (contDiffAt_id.sub contDiffAt_const)

end Corner.ShapeRead
