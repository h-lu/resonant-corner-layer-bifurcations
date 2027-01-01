module
public import Resonant.ShapePair.Separation

@[expose] public noncomputable section
namespace Corner.ShapePair
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}
open ShapeStrip GroundBand Rayleigh
variable {B : Block v P} {u : graph S.A} {σ τ : Bool} {γ D : ℝ}
open Rungs ShapeSpeed
open Passage (ix)
variable {A E : ℝ} {Q : Problem S} {R : Resolution Q} {N : ℕ}

open PairContour (IsPair Off)

def Marks (R : Resolution Q) (L : Levels) (h : ℝ) (m : ℕ) :=
  ∀ k s, R.val (ix k s) = L h k m s

lemma marks (hs : S.L.potential = v.lower) (b : Strip.Bound S M h)
    (R : Resolution (b.problem m)) (ho : ∀ k s, COrdered v M h m (modeIndex k s) (L h k m s)) :
    Marks R L h m := by
  intro k s
  have hp : 0 < modeIndex k s := by unfold modeIndex; split_ifs <;> omega
  exact (OpTime.read_level hs b R (n := ix k s) (by
    rw [ix,Nat.sub_add_cancel hp]
    exact ho k s)).symm

lemma diff (hn : n ≠ 0) : ix n false ≠ ix n true := by
  rw [Passage.ix_low hn,Passage.ix_high hn]
  omega

lemma Rim.inside (H : Rim L h n m a r) (hn : n ≠ 0) (he : Marks R L h m)
    (hk : |R.val k - a| ≤ r) : k = ix n false ∨ k = ix n true :=
  Passage.inside R.mono hn (by rw [he]; exact H.prev) (by rw [he]; exact H.next) hk

lemma Rim.is_pair (H : Rim L h n m a r) (hn : n ≠ 0) (he : Marks R L h m) :
    IsPair R a r (ix n false) (ix n true) := by
  intro k
  refine ⟨fun hk => H.inside hn he hk.le,?_⟩
  rintro (rfl|rfl) <;> rw [he] <;> apply H.both

lemma Rim.off (H : Rim L h n m a r) (hn : n ≠ 0) (he : Marks R L h m) :
    Off R a r := fun _ hk => ((H.is_pair hn he _).mpr (H.inside hn he hk.le)).ne hk

lemma Margin.rim (H : Margin L h n m a r) (hh : 0 < h) (hr : 0 < r) : Rim L h n m a r := by
  refine ⟨by linarith only [H.prev,hr],by linarith only [H.next,hr],fun s => ?_⟩
  linarith only [H.both s,sq_pos_of_pos hh]

lemma Margin.gap (H : Margin L h n m a r) (he : Marks R L h m) (k : ℕ) :
    |R.val k - a| ≤ r-h^2 ∨ 2*r < |R.val k - a| := by
  refine or_iff_not_imp_right.mpr fun hk => ?_
  have hu := Passage.inside R.mono H.pos (r := 2*r) (by rw [he]; exact H.prev)
    (by rw [he]; exact H.next) (le_of_not_gt hk)
  rcases hu with rfl|rfl <;> rw [he] <;> apply H.both

lemma Margin.distance (H : Margin L h n m a r) (he : Marks R L h m) (hr : h^2 ≤ r)
    (k : ℕ) {z : ℂ} (hz : ‖z‖ = r) : h^2 ≤ ‖(R.val k:ℂ) - ((a:ℂ) + z)‖ := by
  rw [← sub_sub]
  rcases H.gap he k with hl|hl
  · have hi := norm_le_norm_sub_add z ((R.val k:ℂ) - a)
    rw [norm_sub_rev,PairContour.dist,hz] at hi
    linarith only [hl,hi]
  have hi := norm_le_norm_sub_add ((R.val k:ℂ) - a) z
  rw [PairContour.dist,hz] at hi
  linarith only [hl,hi,hr]

end Corner.ShapePair
