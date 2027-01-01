module
public import Resonant.ShapeFlow.Gram
public import Resonant.Pencil.Shift

@[expose] public noncomputable section
namespace Corner.ShapePencil
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 460000
open ShapeODE (Profile Sector Growing Plane)
open ShapePulse (Light)
variable {v : Normal} {P : Revolution} {K I : Set ℝ}
  {a b h t x z r s c C ρ ε δ k : ℝ} {l m n j i : ℕ} {p q : Plane}
  {F G U V : Profile} {X Y : ℝ → Line} {m₀ m₁ : ℤ}
  {A B D W T : Plane → Wave} {d e : Plane → ℂ} {α β : ℂ} {f g w u : Wave}
open ShapeAmp Ripple ShapeFlow
open Harmonics.Amplitude (color)
open Strip (Axis)
open Pencil (Clean)
variable {L Q : ShapeAmp.Action} {a₀ b₀ : Axis}

structure Acts (I : Set ℝ) (L : ShapeAmp.Action) : Prop where
  clean : ∀ p ∈ Sector I, ∀ {f}, Clean f → Clean (L p f)
  add : ∀ p ∈ Sector I, ∀ {f g}, Clean f → Clean g → L p (f+g) = L p f + L p g
  scale : ∀ p ∈ Sector I, ∀ {f}, Clean f → ∀ α : ℂ, L p (α • f) = α • L p f
  apply : ∀ {A}, Amp I A → Amp I (fun p => L p (A p))

namespace Acts

lemma op (hl : Acts I L) : ShapeFlow.Operator I L :=
  ⟨fun p hp _ _ hf hg => hl.add p hp hf.1 hg.1,
    fun p hp _ hf => hl.scale p hp hf.1,fun ha => hl.apply ha⟩

lemma identity (I : Set ℝ) : Acts I (fun _ f => f) :=
  ⟨fun _ _ _ hf => hf,fun _ _ _ _ _ _ => rfl,fun _ _ _ _ _ => rfl,fun ha => ha⟩

lemma zero (I : Set ℝ) : Acts I 0 :=
  ⟨fun _ _ _ _ => zero_rapid.1,fun _ _ _ _ _ _ => (zero_add _).symm,
    fun _ _ _ _ _ => (smul_zero _).symm,fun _ => .zero I⟩

lemma plus (hl : Acts I L) (hq : Acts I Q) : Acts I (L+Q) := by
  refine ⟨fun p hp _ hf => ContDiff.add (hl.clean p hp hf) (hq.clean p hp hf),
    fun p hp _ _ hf hg => ?_, fun p hp _ hf α => ?_,fun ha => (hl.apply ha).add (hq.apply ha)⟩
  · simp only [Pi.add_apply,hl.add p hp hf hg,hq.add p hp hf hg]
    abel
  simp only [Pi.add_apply,hl.scale p hp hf,hq.scale p hp hf,smul_add]

lemma minus (hl : Acts I L) (hq : Acts I Q) : Acts I (L-Q) := by
  refine ⟨fun p hp _ hf => ContDiff.sub (hl.clean p hp hf) (hq.clean p hp hf),
    fun p hp _ _ hf hg => ?_,fun p hp _ hf α => ?_,fun ha => (hl.apply ha).sub (hq.apply ha)⟩
  · simp only [Pi.sub_apply,hl.add p hp hf hg,hq.add p hp hf hg]
    abel
  simp only [Pi.sub_apply,hl.scale p hp hf,hq.scale p hp hf,smul_sub]

lemma times (hd : Scalar I d) (hl : Acts I L) : Acts I (fun p f => d p • L p f) := by
  refine ⟨fun p hp _ hf => contDiff_const.mul (hl.clean p hp hf),fun p hp _ _ hf hg => ?_,
    fun p hp _ hf α => ?_,fun ha => .scale hd (hl.apply ha)⟩
  · rw [hl.add p hp hf hg,smul_add]
  rw [hl.scale p hp hf,smul_comm]

lemma comp (hl : Acts I L) (hq : Acts I Q) : Acts I (fun p f => L p (Q p f)) := by
  refine ⟨fun p hp _ hf => hl.clean p hp (hq.clean p hp hf),
    fun p hp _ _ hf hg => ?_,fun p hp _ hf α => ?_,fun ha => hl.apply (hq.apply ha)⟩
  · rw [hq.add p hp hf hg,hl.add p hp (hq.clean p hp hf) (hq.clean p hp hg)]
  rw [hq.scale p hp hf,hl.scale p hp (hq.clean p hp hf)]

lemma sum {ι : Type} (s : Finset ι) {T : ι → ShapeAmp.Action} (h : ∀ i ∈ s, Acts I (T i)) :
    Acts I (∑ i ∈ s, T i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero I
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).plus (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma normal (ho : IsOpen I) : Acts I (fun _ => dz) :=
  ⟨fun _ _ _ hf => Pencil.dz_acts.clean hf 0,
    fun _ _ _ _ hf hg => Pencil.dz_acts.add hf hg 0,
    fun _ _ _ hf => Pencil.dz_acts.scale hf 0,fun ha => ha.normal ho⟩

lemma angle (ho : IsOpen I) : Acts I (fun _ => dx) :=
  ⟨fun _ _ _ hf => Pencil.dx_acts.clean hf 0,
    fun _ _ _ _ hf hg => Pencil.dx_acts.add hf hg 0,
    fun _ _ _ hf => Pencil.dx_acts.scale hf 0,fun ha => ha.angle ho⟩

lemma symbol (ho : IsOpen I) (hf : Growing I m₀ F) :
    Acts I (fun p f => f * field F p) := by
  have hs (p : Plane) (hp : p ∈ Sector I) : Clean (field F p) :=
    Complex.ofRealCLM.contDiff.comp ((Envelope.smooth (ShapePulse.symbolic hf hp.1)).comp
      (contDiff_snd.prodMk contDiff_fst))
  exact ⟨fun p hp _ h => ContDiff.mul h (hs p hp),fun _ _ _ _ _ _ => add_mul ..,
    fun _ _ _ _ _ => smul_mul_assoc ..,fun ha => ha.mul hf ho⟩

end Acts

end Corner.ShapePencil
