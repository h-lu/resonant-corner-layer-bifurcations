module
public import Resonant.Pencil.Action

@[expose] public noncomputable section
namespace Corner.Pencil
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Envelope Falloff
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {F G U V : ℝ → Line} {f g w u : Wave} {v : Normal} {M : Cylinder}
  {i j n m : ℕ} {k h a t z x b C : ℝ} {l : ℤ} {A B D : ℝ → Wave}
  {d e : ℝ → ℂ} {α β : ℂ} {r : Line}
open Harmonics Ripple
variable {P Q : ℝ → Wave → Wave} {q : Window v M} {W T : ℝ → Wave}
open Strip TransportFlow
variable {S : Scale} {Z : Peel.Entries} {I J : Axis} {Y : Strip.Field}


lemma Clean.vertical (hf : Clean f) (z x : ℝ) :
    HasDerivAt (fun t => f t x) (dz f z x) z := by
  have hs : ContDiff ℝ ∞ (fun t => f t x) := ContDiff.comp hf (contDiff_id.prodMk contDiff_const)
  exact (hs.differentiable (by simp) z).hasDerivAt

lemma Clean.angular (hf : Clean f) (z x : ℝ) :
    HasDerivAt (f z) (dx f z x) x := by
  have hs : ContDiff ℝ ∞ (fun t => f z t) := ContDiff.comp (f := fun t : ℝ => (z,t)) (g := Function.uncurry f) hf (contDiff_const.prodMk contDiff_id)
  exact (hs.differentiable (by simp) x).hasDerivAt

lemma Clean.diff (hf : Clean f) (p : ℝ × ℝ) : Clean (Meridian.diff p f) :=
  ((ContDiff.fderiv_right hf (m := ∞) (by simp)).clm_apply contDiff_const)

lemma dz_acts : Acts (fun _ => dz) := by
  refine ⟨fun {f} hf _ => ?_,fun hf hg _ => funext fun z => funext fun x =>
      ((hf.vertical z x).add (hg.vertical z x)).deriv,
    fun hf _ α => funext fun z => funext fun x => ((hf.vertical z x).const_mul α).deriv,
    fun ha => ha.normal⟩
  have he : dz f = Meridian.diff (1,0) f := by
    funext z x
    exact ((ContDiff.differentiable hf (by simp) (z,x)).hasFDerivAt.comp_hasDerivAt z
      ((hasDerivAt_id' z).prodMk (hasDerivAt_const z x))).deriv
  rw [he]
  exact hf.diff _

lemma dx_acts : Acts (fun _ => dx) := by
  refine ⟨fun {f} hf _ => ?_,fun hf hg _ => funext fun z => funext fun x =>
      ((hf.angular z x).add (hg.angular z x)).deriv,
    fun hf _ α => funext fun z => funext fun x => ((hf.angular z x).const_mul α).deriv,
    fun ha => ha.angle⟩
  have he : dx f = Meridian.diff (0,1) f := by
    funext z x
    exact ((ContDiff.differentiable hf (by simp) (z,x)).hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_const x z).prodMk (hasDerivAt_id' x))).deriv
  rw [he]
  exact hf.diff _

lemma symbol (hY : Peel.Symbol Y) :
    Acts (fun _ f => f * toWave (Peel.flip Y)) := by
  have hs : Clean (toWave (Peel.flip Y)) := by
    obtain ⟨_,hy⟩ := hY
    exact Complex.ofRealCLM.contDiff.comp
      ((Envelope.smooth hy).comp (contDiff_snd.prodMk contDiff_fst))
  exact ⟨fun hf _ => ContDiff.mul hf hs,fun _ _ _ => add_mul ..,
    fun _ _ _ => smul_mul_assoc ..,fun ha => hY.action ha⟩

lemma color (hr : Envelope.Smooth r) : Acts (fun _ f => f * Amplitude.color r) :=
  symbol (Peel.Symbol.core hr)

lemma Acts.sum {ι : Type} (s : Finset ι) {T : ι → ℝ → Wave → Wave} (h : ∀ i ∈ s, Acts (T i)) :
    Acts (∑ i ∈ s, T i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Acts.zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).plus (ih fun j hj => h j (Finset.mem_insert_of_mem hj))


end Corner.Pencil
