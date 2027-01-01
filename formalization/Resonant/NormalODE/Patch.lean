module
public import Resonant.NormalODE.ReadTrace
public import Resonant.NormalODE.Polynomial

@[expose] public noncomputable section
namespace Corner.NormalODE
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {O K : Set X} {x y e : X} {F G U : X → Line} {σ t s : ℝ}
    {m n : ℤ} {i j k l : ℕ} {p q : X → ℝ} {u f V : Line}

variable {S T : Set X} {a b c : Series X} {v : Normal}


structure Split (O S : Set X) : Prop where
  yes : IsOpen (O ∩ S)
  no : IsOpen (O \ S)

omit [NormedSpace ℝ X] in
lemma Split.op (h : Split O S) : IsOpen O := by
  simpa using h.yes.union h.no

def blend (S : Set X) (F G : X → Line) (x : X) := if x ∈ S then F x else G x

def joinSeries (S : Set X) (a b : Series X) : Series X :=
  fun σ k x => if x ∈ S then a σ k x else b σ k x

lemma Both.paste [FiniteDimensional ℝ X] (hs : Split O S) (hy : Both (O ∩ S) m F) (hn : Both (O \ S) m G)
    (he : EqOn U F (O ∩ S)) (he' : EqOn U G (O \ S)) :
    Both O m U := by
  intro σ hσ
  apply Symbol.localize
  intro x hx
  by_cases h : x ∈ S
  · exact ⟨_,hs.yes,⟨hx,h⟩,hy.congr hs.yes he σ hσ⟩
  exact ⟨_,hs.no,⟨hx,h⟩,hn.congr hs.no he' σ hσ⟩

lemma Schwartz.restrict (hf : Schwartz O F) (hs : S ⊆ O) : Schwartz S F :=
  fun _ => (hf _).restrict hs

lemma Split.rapid [FiniteDimensional ℝ X] (hs : Split O S) (hy : Schwartz (O ∩ S) F) (hn : Schwartz (O \ S) G) :
    Schwartz O (blend S F G) :=
  fun _ => Both.paste hs (hy _) (hn _) (fun _ hx => ite_eq_left hx.2) (fun _ hx => ite_eq_right hx.2)

lemma Split.expansion [FiniteDimensional ℝ X] (hs : Split O S) (hy : ExpansionAt (O ∩ S) m a F)
    (hn : ExpansionAt (O \ S) m b G) :
    ExpansionAt O m (joinSeries S a b) (blend S F G) := by
  constructor
  · intro σ hσ k x hx
    by_cases h : x ∈ S
    · exact (hy.1 σ hσ k x ⟨hx,h⟩).congr_of_eventuallyEq
        ((hs.yes.eventually_mem ⟨hx,h⟩).mono fun _ hz => ite_eq_left hz.2)
    exact (hn.1 σ hσ k x ⟨hx,h⟩).congr_of_eventuallyEq
      ((hs.no.eventually_mem ⟨hx,h⟩).mono fun _ hz => ite_eq_right hz.2)
  intro r
  refine Both.paste hs (hy.2 r) (hn.2 r) ?_ ?_
  · intro x hx
    ext t
    simp [poly,part,mono,joinSeries,coeff,blend,hx.2]
  intro x hx
  ext t
  simp [poly,part,mono,joinSeries,coeff,blend,hx.2]

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
lemma join_rec (hy : Recurrence (O ∩ S) p m a b) (hn : Recurrence (O \ S) p m a c) :
    Recurrence O p m a (joinSeries S b c) := by
  intro σ hσ k x hx
  by_cases h : x ∈ S
  · simpa only [joinSeries,ite_eq_left h] using hy σ hσ k x ⟨hx,h⟩
  simpa only [joinSeries,ite_eq_right h] using hn σ hσ k x ⟨hx,h⟩

end Corner.NormalODE
