module
public import Resonant.Recurrence.Event
public import Resonant.Recurrence.Select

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


open Transversality
variable {m : Line} {W : ℝ → ℝ → Field N} {hp : Smooth B.d.closed p}

lemma forced_two (ha : admits B D U C M R s p hp)
    (he : restricted B hp ∉ bad B D U M R s true)
    (hb : Branches (B.d.mean p) D C M 0 R (R^s) n m W) : Two m (R^s) := by
  apply two_of_nonsingular hb
  intro t ht f hf
  let B' := Common.replace B hp
  have hu : Realizes B' f (sample B f) := read_sample B (classical_cont (d := B.d) hf.2.1.1.2.1)
  have hi : (linear (timeH R t) (sample B f) (restricted B hp)).IsInvertible := by
    by_contra hh
    exact he ⟨t,ht,by simp,_,ha _ ht _ hf,solution (B := B') hf.2.1.1 hu,fun _ => hh⟩
  exact onto_regular (B := B') hf.2.1.1.1 hu hi.surjective

lemma forced_gap (hR : 0 < R) (ha : admits B D U C M R s p hp)
    (he : restricted B hp ∉ bad B D U M R s false)
    (hb : Branches (B.d.mean p) D C M 0 R (R^s) n m W) : 0 < m 0 := by
  have hr := Real.rpow_nonneg hR.le s
  apply positive_of_empty hb hr
  rintro ⟨f,hf⟩
  have hu : Realizes (Common.replace B hp) f (sample B f) :=
    read_sample B (classical_cont (d := B.d) hf.2.1.1.2.1)
  have ht : |(0:ℝ)| ≤ R^s := by rwa [abs_zero]
  apply he
  refine ⟨0,ht,fun _ => rfl,sample B f,ha _ ht _ ?_,?_,by simp⟩
  · rw [Isolate.time_zero]
    exact hf
  rw [Isolate.time_zero]
  exact solution (B := Common.replace B hp) hf.2.1.1 hu

theorem generic_returns (hv : Calibrated v₀) (hD : Label B.d D) (hu : Reference v₀ B.d D U)
    (hh : Down H) (hr : r < B.d.r₀) (C : ℝ) (hM : 2 ≤ M) (hs : 1 < s)
    (hd : ∀ σ, dense B D r U H M s σ) :
    Generic B.d (CollarMeans B.d D r) fun p => returns (B.d.mean p) D H C M s := by
  apply Transversality.mono (Transversality.both (generic_event hu.1 hh hs (hd true))
    (generic_event hu.1 hh hs (hd false)))
  rintro p hp ⟨ht,hf⟩
  have ha := eventual_admits hv hD hu hh hr hp C hM hs
  exact ⟨((ht hp.1).and_eventually ha).mono fun _ h _ _ _ => forced_two h.2 h.1,
    ((hf hp.1).and_eventually ha).mono fun i h _ _ _ => forced_gap (hh.1 i) h.2 h.1⟩

theorem of_dense (hv : Calibrated v₀) (hD : Label B.d D) (hne : D.Nonempty)
    (hu : Reference v₀ B.d D U) (hi : Isolated B.d U H L A 2) (hr : r ∈ Ioo 0 B.d.r₀)
    (hd : ∀ᶠ M : ℕ in atTop, ∀ᶠ s : ℝ in atTop, ∀ σ, dense B D r U H M s σ) :
    Typical B.d D U H L r := by
  apply typical B.ok hv hD hne hu hi hr
  filter_upwards [hd,eventually_ge_atTop 2] with M hd hM
  exact Eventually.of_forall fun C => (hd.and (eventually_gt_atTop 1)).mono fun s h =>
    generic_returns hv hD hu hi.1 hr.2 C hM h.2 h.1

end Corner.Recurrence
