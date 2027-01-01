module
public import Resonant.NormalODE.Patch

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


def branch (v : Normal) (S : Set X) (p : X → ℝ) (x : X) :=
  scaled (if x ∈ S then v.lower else v.upper) (p x)

def allowed (v : Normal) (O S : Set X) (p q : X → ℝ) :=
  {x ∈ O | RegularShift (branch v S p x) (q x)}

lemma allowed_open (hV : Matched V) (ho : IsOpen O) (hp : Positive O p)
    (hq : SmoothOn O q) : IsOpen {x ∈ O | RegularShift (scaled V (p x)) (q x)} := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  have ht : ContinuousAt (fun z => q z / p z ^ 2) x :=
    (hq x hx.1).continuousAt.div ((hp.1 x hx.1).continuousAt.pow _)
      (pow_ne_zero _ (hp.2 _ hx.1).ne')
  filter_upwards [ho.eventually_mem hx.1,ht.eventually
    ((shift_open hV).eventually_mem ((regular_iff (hp.2 _ hx.1)).mp hx.2))] with z hz h
  exact ⟨hz,(regular_iff (hp.2 _ hz)).mpr h⟩

lemma Split.allowed_split (hs : Split O S) (hv : Calibrated v)
    (hp : Positive O p) (hq : SmoothOn O q) : Split (allowed v O S p q) S := by
  constructor
  · convert allowed_open hv.lower hs.yes (hp.restrict inter_subset_left)
      (q := q) (fun _ hx => hq _ hx.1) using 1
    ext x
    by_cases h : x ∈ S <;> simp [allowed,branch,h]
  convert allowed_open hv.upper hs.no (hp.restrict sdiff_subset)
    (q := q) (fun _ hx => hq _ hx.1) using 1
  ext x
  by_cases h : x ∈ S <;> simp [allowed,branch,h]

variable [FiniteDimensional ℝ X]

lemma Split.polynomial (hs : Split O S) (hv : Calibrated v)
    (hp : Positive O p) (hq : Positive O q) (hpq : ∀ x ∈ O, p x^3 = q x)
    (hf : ExpansionAt O m a F) :
    ∃ U b, ExpansionAt O (m-1) b U ∧ Recurrence O q m a b ∧
      (Schwartz O F → Schwartz O U) ∧
      ∀ x ∈ O, Exact (branch v S p x) (F x) (U x) ∧
        ∀ w, Exact (branch v S p x) (F x) w → w = U x := by
  obtain ⟨U,b,hu,hr,hsu,he⟩ := NormalODE.polynomial hv.lower hv.no_zero hs.yes
    (hp.restrict inter_subset_left) (hq.restrict inter_subset_left)
    (fun _ hx => hpq _ hx.1) (hf.restrict inter_subset_left)
  obtain ⟨W,c,hw,ht,hsw,hf'⟩ := NormalODE.polynomial hv.upper (upper_regular hv) hs.no
    (hp.restrict sdiff_subset) (hq.restrict sdiff_subset)
    (fun _ hx => hpq _ hx.1) (hf.restrict sdiff_subset)
  refine ⟨_,_,hs.expansion hu hw,join_rec hr ht,
    fun h => hs.rapid (hsu (h.restrict inter_subset_left)) (hsw (h.restrict sdiff_subset)),?_⟩
  intro x hx
  by_cases h : x ∈ S
  · simpa only [branch,blend,ite_eq_left h] using he x ⟨hx,h⟩
  simpa only [branch,blend,ite_eq_right h] using hf' x ⟨hx,h⟩


lemma rapid_direct (hV : Matched V) (ho : IsOpen O) (hp : Positive O p)
    (hq : SmoothOn O q) (hn : ∀ x ∈ O, RegularShift (scaled V (p x)) (q x))
    (hf : Schwartz O F) :
    ∃ U, Schwartz O U ∧ ∀ x ∈ O,
      ShiftedSolve (scaled V (p x)) (F x) (U x) (q x) ∧
        ∀ w, ShiftedSolve (scaled V (p x)) (F x) w (q x) → w = U x := by
  obtain ⟨U,he,hu⟩ := scaled_direct hV ho hp hq hn (hf _)
  exact ⟨U,fun m => by simpa using hu (m+1) (hf _),he⟩

lemma Split.direct (hs : Split O S) (hv : Calibrated v)
    (hp : Positive O p) (hq : SmoothOn O q) (hf : Schwartz O F) :
    ∃ U, Schwartz (allowed v O S p q) U ∧ ∀ x ∈ allowed v O S p q,
      ShiftedSolve (branch v S p x) (F x) (U x) (q x) ∧
        ∀ w, ShiftedSolve (branch v S p x) (F x) w (q x) → w = U x := by
  have hs' := hs.allowed_split hv hp hq
  have hy : allowed v O S p q ∩ S ⊆ O := fun _ hx => hx.1.1
  have hn : allowed v O S p q \ S ⊆ O := fun _ hx => hx.1.1
  obtain ⟨U,hu,he⟩ := rapid_direct hv.lower hs'.yes (hp.restrict hy)
    (q := q) (fun _ hx => hq _ (hy hx)) (fun x hx => by
      simpa only [branch,ite_eq_left hx.2] using hx.1.2) (hf.restrict hy)
  obtain ⟨W,hw,he'⟩ := rapid_direct hv.upper hs'.no (hp.restrict hn)
    (q := q) (fun _ hx => hq _ (hn hx)) (fun x hx => by
      simpa only [branch,ite_eq_right hx.2] using hx.1.2) (hf.restrict hn)
  refine ⟨_,hs'.rapid hu hw,fun x hx => ?_⟩
  by_cases h : x ∈ S
  · simpa only [branch,blend,ite_eq_left h] using he x ⟨hx,h⟩
  simpa only [branch,blend,ite_eq_right h] using he' x ⟨hx,h⟩

lemma Split.ground (hs : Split O S) (hv : Calibrated v) (hp : Positive O p)
    (hc : ∀ x ∈ O, 0 < q x) (hf : Schwartz O F)
    (horth : ∀ x ∈ O, x ∈ S → OrthogonalLine (fun s => q x * v.φ (p x*s)) (F x)) :
    ∃ U, Schwartz O U ∧ ∀ x ∈ O, x ∈ S →
        let eqn := fun w => ShiftedSolve (branch v S p x) (F x) w (v.a * p x ^ 2) ∧
          OrthogonalLine (fun s => q x * v.φ (p x*s)) w
        eqn (U x) ∧ ∀ w, eqn w → w = U x := by
  obtain ⟨U,hu,he⟩ := scaled_ground hv hs.yes (hp.restrict inter_subset_left)
    (c := q) (fun _ hx => hc _ hx.1) (hf.restrict inter_subset_left)
    (fun x hx => horth x hx.1 hx.2)
  have hz : Schwartz (O \ S) 0 := fun _ _ _ => Symbol.zero _ _ _
  refine ⟨_,hs.rapid hu hz,fun x hx h => ?_⟩
  simpa only [branch,blend,ite_eq_left h] using he x ⟨hx,h⟩

end Corner.NormalODE
