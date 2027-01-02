module
public import Resonant.Transversality.Collar

@[expose] public noncomputable section
namespace Corner.Transversality
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 550000
open scoped ContDiff
open MeasureTheory TopologicalSpace TauCeti Physical Nonlinear Folds
open scoped RealInnerProductSpace
variable {N : ℕ} {d : Data N} {B : Base N} {x y : E N} {D K U : Set (E N)} {p f g φ : Field N}
  {i j n M : ℕ} {a b k h r s t R C ε : ℝ} {u v w z : X B} {H : ℕ → ℝ}
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {π : Z →L[ℝ] X B} {c : Z}


def regularWindows (d : Data N) (D : Set (E N)) (H : ℕ → ℝ) (C : ℝ) (M : ℕ) (s : ℝ) :=
  ∀ᶠ i in atTop, (∀ f, Layer d D C M 0 (H i) f → Regular d (H i) f) ∧
    ∀ n m W, Branches d D C M 0 (H i) (H i^s) n m W →
      Two m (H i^s) ∨ TwoFolds d (H i) (H i^s) m W

lemma regular_windows (hK : Testing B.d D r K) (hD : Label B.d D) (hr : r < B.d.r₀)
    (hh : Down H) (hs : 1 < s) (C : ℝ) (M : ℕ)
    (ho : all 1 0 (interior K) (mean B))
    (hc : ∀ i, all 0 ((H i)^3) (interior K) (mean B)) :
    regularWindows B.d D H C M s := by
  have he := eventually_clear hK hD hr C M
  filter_upwards [(Isolate.down hh).eventually he,Common.Series.down_one hh he,Isolate.shorter hh hs]
    with i hi ht hs
  rw [Real.rpow_one] at hs
  exact ⟨centers (hc i) hi,fun _ _ _ => alternatives ho (fun t h => ht t (h.trans hs.le))⟩

theorem generic_windows (hd : Geometry d) (hD : Label d D) (hne : D.Nonempty)
    (hr : r ∈ Ioo 0 d.r₀) (hh : Down H) (hs : 1 < s) (C : ℝ) (M : ℕ) :
    Generic d (CollarMeans d D r) (fun p => regularWindows (d.mean p) D H C M s) := by
  let B : Base N := ⟨d,hd⟩
  obtain ⟨K,hK⟩ := testing hd hD hne hr
  have hU : Room B (interior K) :=
    ⟨isOpen_interior,interior_subset.trans hK.inside,hK.ne⟩
  apply mono (generic_surjective hU hK.sub H)
  intro p hp he
  obtain ⟨ho,hc⟩ := he hp.1
  have hK' : Testing (d.mean p) D r K := ⟨hK.sub,hK.inside,hK.ne,hK.positive⟩
  exact regular_windows (B := Common.replace B hp.1) hK'  hD hr.2 hh hs C M ho hc

end Corner.Transversality
