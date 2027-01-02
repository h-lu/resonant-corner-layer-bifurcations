module
public import Resonant.NormalODE.Scaled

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


variable {a b : Series X}

lemma Exact.add {f g u w : Line} (h : Exact V f u) (h' : Exact V g w) :
    Exact V (f+g) (u+w) :=
  ⟨h.1.add h'.1,h.2.1.add h'.2.1,fun s => by rw [A_add _ h.1 h'.1,h.2.2,h'.2.2,Pi.add_apply]⟩

lemma Exact.unique {w : Line} {r : ℝ} (hr : 0 < r) (hV : Matched V) (hn : RegularShift V 0)
    (h : Exact (scaled V r) f u) (h' : Exact (scaled V r) f w) : u = w :=
  solve_tilt hr hV hn h.1 h.2.1 h.2.2 h'.1 h'.2.1 h'.2.2

lemma Both.congr (h : Both O m F) (ho : IsOpen O) (he : EqOn G F O) : Both O m G :=
  fun _ hσ => (h _ hσ).congr ho he

variable [FiniteDimensional ℝ X]

lemma restore (hV : Matched V) (hn : RegularShift V 0) (ho : IsOpen O) (hp : Positive O p)
    (hb : Regular O b) (hl : m-l ≤ -1)
    (hr : Both O (m-l) (F - act (potential V p) (poly (m-1) b l))) :
    ∃ U, Both O (m-1-l) (U - poly (m-1) b l) ∧
      ∀ x ∈ O, Exact (scaled V (p x)) (F x) (U x) := by
  obtain ⟨Y,hy,hs⟩ := small hV hn ho hp hr hl
  have ht := hb.poly_symbol ho (m-1) l
  refine ⟨Y + poly (m-1) b l,?_,fun x hx => ?_⟩
  · rwa [add_sub_cancel_right,show m-1-l = m-l-1 by ring]
  · have h0 : Exact (scaled V (p x)) (act (potential V p) (poly (m-1) b l) x)
        (poly (m-1) b l x) :=
      ⟨(ht.reg.slice hx).of_le (by simp),ht.bound.growth hx,fun _ => rfl⟩
    have hh := (hs _ hx).add h0
    rwa [Pi.sub_apply,sub_add_cancel] at hh

lemma regularity_of_eq (hV : Matched V) (hn : RegularShift V 0) (ho : IsOpen O)
    (hp : Positive O p) (he : ∀ x ∈ O, Exact (scaled V (p x)) (F x) (U x))
    (hf : Schwartz O F) : Schwartz O U := by
  intro m
  obtain ⟨Y,hy,hs⟩ := small hV hn ho hp (hf (min m (-1))) (min_le_right _ _)
  exact (hy.mono (by omega : min m (-1)-1 ≤ m)).congr ho
    fun _ hx => Exact.unique (hp.2 _ hx) hV hn (he _ hx) (hs _ hx)

/-- Choose one truncation for existence. Uniqueness identifies every
longer division with the same physical solution, at all orders. -/
lemma polynomial (hV : Matched V) (hn : RegularShift V 0) (ho : IsOpen O)
    (hp : Positive O p) (hq : Positive O q) (hpq : ∀ x ∈ O, p x^3 = q x)
    (hf : ExpansionAt O m a F) :
    ∃ U b, ExpansionAt O (m-1) b U ∧ Recurrence O q m a b ∧
      (Schwartz O F → Schwartz O U) ∧
      ∀ x ∈ O, Exact (scaled V (p x)) (F x) (U x) ∧
        ∀ w, Exact (scaled V (p x)) (F x) w → w = U x := by
  have ht := hp.ends ho hV.smooth (Decay.correction_tail hV.transfer hV.even) hpq
  obtain ⟨b,hb,hd,hr⟩ := hf.formal_inverse hq ho ht
  obtain ⟨U,_,he⟩ := restore hV hn ho hp hb (l := m.toNat+1) (by omega) (hr _)
  have hu (x) (hx : x ∈ O) (w : Line) (hw : Exact (scaled V (p x)) (F x) w) :
      w = U x := hw.unique (hp.2 _ hx) hV hn (he x hx)
  refine ⟨U,b,⟨hb,fun l => ?_⟩,hd,regularity_of_eq hV hn ho hp he,fun x hx => ⟨he x hx,hu x hx⟩⟩
  let k := l + m.toNat + 1
  have hk : l ≤ k := by unfold k; omega
  obtain ⟨Y,hy,hs⟩ := restore hV hn ho hp hb (l := k) (by unfold k; omega) (hr _)
  have hsmall := hy.mono (by omega : m-1-k ≤ m-1-l)
  have hh := hsmall.plus (hb.trim ho (m-1) hk) ho
  rw [sub_add_sub_cancel] at hh
  exact hh.congr ho fun x hx => by rw [Pi.sub_apply,Pi.sub_apply,hu x hx _ (hs x hx)]

end Corner.NormalODE
