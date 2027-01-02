module
public import Resonant.Recurrence.Open

@[expose] public noncomputable section
namespace Corner.Recurrence
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 550000
open scoped ContDiff
open MeasureTheory TopologicalSpace TauCeti Physical Outside Nonlinear Folds Reduce Away Locality
open scoped RealInnerProductSpace
variable {N : ℕ} {d e : Data N} {B : Base N} {x y : E N} {D : Set (E N)} {p f g φ : Field N}
  {i j n M : ℕ} {a b c k h r s t R C ε L A : ℝ} {u v w z : X B} {H : ℕ → ℝ}
  {v₀ : Normal} {U V : Family N} {σ : Bool}
  {ι : Type} {l : Filter ι}


/-- A tail union in the relative topology of the original mean space. -/
def event (B : Base N) (D : Set (E N)) (r : ℝ) (U : Family N) (H : ℕ → ℝ)
    (M : ℕ) (s : ℝ) (σ : Bool) (j : ℕ) :=
  {p | ∃ hp : p ∈ CollarMeans B.d D r, ∃ i ≥ j,
    Live B.d U (H i) s ∧ restricted B hp.1 ∉ bad B D U M (H i) s σ}

lemma open_event (hp : p ∈ event B D r U H M s σ j) :
    ∃ n : ℕ, ∃ ε > 0, ∀ q ∈ CollarMeans B.d D r, Close B.d n ε q p →
      q ∈ event B D r U H M s σ j := by
  obtain ⟨hp,i,hi,hl,he⟩ := hp
  obtain ⟨δ,hδ,hs⟩ := Metric.isOpen_iff.mp (bad_closed hl D M σ).isOpen_compl _ he
  exact ⟨0,δ,hδ,fun q hq hc => ⟨hq,i,hi,hl,hs (close_dist hδ
    (fun _ hx => (hq.1 _ hx).continuousAt.continuousWithinAt)
    (fun _ hx => (hp.1 _ hx).continuousAt.continuousWithinAt) hc)⟩⟩

def dense (B : Base N) (D : Set (E N)) (r : ℝ) (U : Family N) (H : ℕ → ℝ)
    (M : ℕ) (s : ℝ) (σ : Bool) :=
  ∀ p ∈ CollarMeans B.d D r, ∀ n : ℕ, ∀ ε > 0, ∃ᶠ i in atTop, ∃ q,
    ∃ hq : q ∈ CollarMeans B.d D r, Close B.d n ε q p ∧
      restricted B hq.1 ∉ bad B D U M (H i) s σ

lemma generic_event (hu : SmoothN B.d U) (hh : Down H) (hs : 1 < s)
    (hd : dense B D r U H M s σ) :
    Generic B.d (CollarMeans B.d D r) fun p =>
      ∀ hp : Smooth B.d.closed p, ∃ᶠ i in atTop,
        restricted B hp ∉ bad B D U M (H i) s σ := by
  refine ⟨event B D r U H M s σ,fun j => ⟨fun _ h => h.choose,fun _ => open_event,?_⟩,?_⟩
  · intro p hp n ε hε
    obtain ⟨i,⟨q,hq,he,hn⟩,hi,hl⟩ :=
      ((hd p hp n ε hε).and_eventually ((eventually_ge_atTop j).and (live hu hh hs))).exists
    exact ⟨q,⟨hq,i,hi,hl,hn⟩,he⟩
  intro p hp h hp'
  apply frequently_atTop.mpr
  intro j
  obtain ⟨_,i,hi,_,he⟩ := h j
  exact ⟨i,hi,he⟩

end Corner.Recurrence
