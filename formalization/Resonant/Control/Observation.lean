module
public import Resonant.Control.Rapid

@[expose] public noncomputable section
namespace Corner.Control
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 420000
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {F G : Controls → X} {A : Controls → X →L[ℝ] Y} {U : Controls → Y}
  {a b c C K L h : ℝ} {H : ℕ → ℝ} {n i : ℕ}
  {f g : ℕ → Controls → X} {u : ℕ → Controls → Y} {T : ℕ → Controls → X →L[ℝ] Y}
open Directional
variable {hh : Down H} {P Q : ℕ → Controls → ℝ → X}
  {R : ℕ → Controls → ℝ → Y} {S : ℕ → Controls → ℝ → ℝ}
  {W : ℕ → Controls → ℝ → X →L[ℝ] Y} {s : ℕ → ℝ}

def only (_ : Point) : Set Unit := univ
def observe (f : ℕ → Controls → X) (z : Point) (a : ℝ) (_ : Unit) := line f z a

lemma compact : ∀ᶠ i in (indexed hh ControlLine).l, IsCompact (only i) :=
  Eventually.of_forall fun _ => isCompact_univ

lemma Poly.finish (hf : Poly H f) (hh : Down H) :
    ∃ C > (0:ℝ), ∀ᶠ i in atTop, Bound (f i) (C*H i^(-C)) := by
  obtain ⟨a,c,hc,h⟩ := hf
  have hg : Variation.Growth atTop H (fun i => c*H i ^ a) :=
    ⟨c,hc,a,h.mono fun _ hi => ⟨hi.nonneg,le_rfl⟩⟩
  obtain ⟨C,hC,he⟩ := hg.finish (RankOne.centers hh).scale
  exact ⟨C,hC,(h.and he).mono fun _ hi => hi.1.mono hi.2⟩

lemma Poly.one (hf : Poly H f) (hh : Down H) :
    One (indexed hh ControlLine) only (observe f) := by
  obtain ⟨C,hC,h⟩ := hf.finish hh
  refine One.of_first compact (Eventually.of_forall fun _ => continuousOn_const) hC
    (indexed_iff.mpr ?_)
  filter_upwards [h] with i hi j
  obtain ⟨v,hv,hb⟩ := (hi _ j.1.2).2 _ j.2.2
  refine ⟨fun _ => v,⟨fun _ _ => hv,?_⟩,fun _ _ => ⟨?_,hb⟩⟩
  · rw [hasDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff] at hv
    intro ε hε
    filter_upwards [hv hε] with a ha x _
    simpa only [zero_add,Real.norm_eq_abs] using! ha
  · change ‖line f (i,j) 0‖ ≤ _
    rw [line_zero]
    exact (hi _ j.1.2).1

lemma poly_of_one (h : One (indexed hh ControlLine) only (observe f)) :
    Poly H f := by
  obtain ⟨C,hC,hb⟩ := h.out
  refine ⟨-C,C,hC,?_⟩
  filter_upwards [indexed_iff.mp hb] with i hi r hr
  have hv (u : Controls) (hu : Box u) :
      ∃ v, HasDerivAt (fun a => f i (move r u a)) v 0 ∧
        ‖f i (move r u 0)‖ ≤ C*H i^(-C) ∧ ‖v‖ ≤ C*H i^(-C) := by
    obtain ⟨v,hv,hb⟩ := hi (⟨r,hr⟩,⟨u,hu⟩)
    exact ⟨v (),hv.1 () trivial,hb () trivial⟩
  constructor
  · simpa only [FiniteMean.move_zero] using (hv r hr).choose_spec.2.1
  intro u hu
  obtain ⟨v,hd,_,hb⟩ := hv u hu
  exact ⟨v,hd,hb⟩


end Corner.Control
