module
public import Resonant.RaySeries.Gram
public import Resonant.Peel.Matrix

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


def Clean (f : Wave) := ContDiff ℝ ∞ (Function.uncurry f)

structure Acts (P : ℝ → Wave → Wave) : Prop where
  clean : ∀ {f}, Clean f → ∀ k, Clean (P k f)
  add : ∀ {f g}, Clean f → Clean g → ∀ k, P k (f+g) = P k f + P k g
  scale : ∀ {f}, Clean f → ∀ k (α : ℂ), P k (α • f) = α • P k f
  apply : ∀ {A}, Amplitude A → Amplitude (fun k => P k (A k))

namespace Acts

lemma op (hp : Acts P) : Operator P :=
  ⟨fun hf hg => hp.add hf.1 hg.1,fun hf => hp.scale hf.1,fun ha => hp.apply ha⟩

lemma identity : Acts (fun _ f => f) :=
  ⟨fun hf _ => hf,fun _ _ _ => rfl,fun _ _ _ => rfl,fun ha => ha⟩

lemma zero : Acts 0 :=
  ⟨fun _ _ => zero_rapid.1,fun _ _ _ => (zero_add _).symm,fun _ _ _ => (smul_zero _).symm,
    fun _ => .zero⟩

lemma plus (hp : Acts P) (hq : Acts Q) : Acts (P+Q) := by
  refine ⟨fun hf k => ContDiff.add (hp.clean hf k) (hq.clean hf k),fun hf hg k => ?_,
    fun hf k α => ?_,fun ha => (hp.apply ha).add (hq.apply ha)⟩
  · simp only [Pi.add_apply,hp.add hf hg,hq.add hf hg]
    abel
  simp only [Pi.add_apply,hp.scale hf,hq.scale hf,smul_add]

lemma minus (hp : Acts P) (hq : Acts Q) : Acts (P-Q) := by
  refine ⟨fun hf k => ContDiff.sub (hp.clean hf k) (hq.clean hf k),fun hf hg k => ?_,
    fun hf k α => ?_,fun ha => (hp.apply ha).sub (hq.apply ha)⟩
  · simp only [Pi.sub_apply,hp.add hf hg,hq.add hf hg]
    abel
  simp only [Pi.sub_apply,hp.scale hf,hq.scale hf,smul_sub]

lemma times (hd : Scalar d) (hp : Acts P) : Acts (fun k f => d k • P k f) := by
  refine ⟨fun hf k => contDiff_const.mul (hp.clean hf k),fun hf hg k => ?_,
    fun hf k α => ?_,fun ha => .scale hd (hp.apply ha)⟩
  · rw [hp.add hf hg,smul_add]
  rw [hp.scale hf,smul_comm]

lemma comp (hp : Acts P) (hq : Acts Q) : Acts (fun k f => P k (Q k f)) := by
  refine ⟨fun hf k => hp.clean (hq.clean hf k) k,fun hf hg k => ?_,fun hf k α => ?_,
    fun ha => hp.apply (hq.apply ha)⟩
  · rw [hq.add hf hg,hp.add (hq.clean hf k) (hq.clean hg k)]
  rw [hq.scale hf,hp.scale (hq.clean hf k)]

end Acts


end Corner.Pencil
