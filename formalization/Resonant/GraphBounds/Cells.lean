module
public import Resonant.GraphBounds.Algebra

@[expose] public noncomputable section
namespace Corner.GraphBounds
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {F G : Line} {a b C h z x t k : ℝ} {i j n m l : ℕ} {α β : ℂ}
  {f g u w : Wave} {p q : Plane} {I J : Axis}
open Words
variable {d e : Letter} {s r : List Letter} {P Q : Strip.Field}
variable {y y' : H} {c : ℝ} {T U : Words.Pairing}
open Away
variable {ι : Type} {R : Regime ι} {A D : ι → Words.Pairing}
  {B K : ι → ℝ} {Y W : ι → Wave} {χ : ι → ℂ} {E : ι → Strip.Field}


def shift : List Letter → Strip.Field → Strip.Field
  | [], P => P
  | d::s, P => shift s (slope d P)

def Symbol (R : Regime ι) (E : ι → Strip.Field) :=
  (∀ᶠ i in R.l, Words.Multiplier (E i)) ∧
  ∀ s, ∃ K, Growth R K ∧ ∀ᶠ i in R.l, ∀ p, |shift s (E i) p| ≤ K i

lemma Symbol.step (hE : Symbol R E) (d : Letter) :
    Symbol R (fun i => slope d (E i)) :=
  ⟨hE.1.mono fun _ h => h.slope' d, fun s => hE.2 (d::s)⟩

lemma Symbol.modest (hE : Symbol R E) (S : Scale) (I J : Axis) :
    Moderate R S (fun i => cell (E i) I J) := by
  obtain ⟨K,hk,he⟩ := hE.2 []
  refine ⟨K,hk,?_⟩
  filter_upwards [hE.1,he] with i hi hv g f hg hf
  exact factor S hg hf I J hi.1.continuous hv

lemma Symbol.regular (hE : Symbol R E) (S : Scale) (I J : Axis) :
    Regular R S (fun i => cell (E i) I J) := by
  intro s
  induction s generalizing E I J with
  | nil => exact hE.modest S I J
  | cons d s ih =>
    have he : Same R (fun i => comm d (cell (E i) I J)) (fun i g f =>
        conj (defect d I) * cell (E i) 0 J g f + defect d J * cell (E i) I 0 g f -
        cell (slope d (E i)) I J g f) :=
      hE.1.mono fun _ hi _ _ hg hf => comm_cell hi d I J hg hf
    apply Moderate.congr _ (he.iter s)
    simp only [iterate_sub,iterate_add,iterate_mul]
    exact (((ih hE 0 J).mul (Cost.const R _)).add ((ih hE I 0).mul (Cost.const R _))).sub
      (ih (hE.step d) I J)

lemma shift_zero (s : List Letter) : shift s 0 = 0 := by
  induction s with
  | nil => rfl
  | cons d s ih =>
    have hz : slope d 0 = 0 := by
      funext p
      simp [Words.slope]
    rw [shift,hz,ih]

lemma Symbol.one (R : Regime ι) : Symbol R (fun _ => 1) := by
  refine ⟨Eventually.of_forall fun _ => Words.one,fun s =>
    ⟨_,Variation.Growth.const (a := 1) zero_le_one,Eventually.of_forall fun i p => ?_⟩⟩
  cases s with
  | nil => simp [shift]
  | cons d s =>
    have hz : slope d 1 = 0 := by
      funext p
      change fderiv ℝ (fun _ : Plane => (1:ℝ)) p (dir d) = 0
      simp
    simp [shift,hz,shift_zero]

lemma regular_bracket (R : Regime ι) (S : Scale) :
    Regular R S (fun _ => bracket) := by
  apply ((Symbol.one R).regular S 0 0).congr
  exact Eventually.of_forall fun _ g f _ _ => (cell_one 0 0 f g).symm


end Corner.GraphBounds
