module
public import Resonant.Locality.Ordered
public import Resonant.Isolate.Speed

@[expose] public noncomputable section
namespace Corner.Locality
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open MeasureTheory TopologicalSpace Physical Outside Nonlinear Folds Reduce Away
open scoped RealInnerProductSpace
variable {N : ℕ} {d e : Data N} {B B' : Base N} {x y z : E N} {D Ω T : Set (E N)} {U V F G : Family N}
  {v : Normal} {u w f g φ ψ : Field N} {i j k n : ℕ} {a b c h r s t : ℝ}
  {ι : Type} {R : Regime ι} {S : Set ℝ} {α β : ι → ℝ} {Y W : ι → Field N} {p q : ι → X B}


def IndexGap (d : Data N) (h : ℝ) (u : Field N) (i : ℕ) (b r : ℝ) :=
  ∀ j t, Ordered d h u j t → j ≠ i → r ≤ |t-b|

lemma IndexGap.count (A : Resolution B h u) (ho : Ordered B.d h u i b)
    (hg : IndexGap B.d h u i b r) (hr : 0 < r) : Count B.d h u {b} 1 := by
  obtain ⟨k,rfl,rfl⟩ := order_succ A ho
  have he : A.val ⁻¹' {A.val k} = {k} := by
    ext j
    change A.val j = A.val k ↔ j = k
    refine ⟨fun hh => by_contra fun hn => ?_,fun h => congrArg _ h⟩
    have h' := hg _ _ (order A j) (fun he => hn (Nat.succ.inj he))
    rw [hh,sub_self,abs_zero] at h'
    exact hr.not_ge h'
  simpa only [he,ncard_singleton] using A.count (bddAbove_singleton (a := A.val k))

lemma IndexGap.of_separated (A : Resolution B h u) (ho : Ordered B.d h u i b)
    (hg : SeparatedAt B.d h u b r) : IndexGap B.d h u i b (h^r) := by
  obtain ⟨k,rfl,rfl⟩ := order_succ A ho
  intro j z h hz
  obtain ⟨l,rfl,rfl⟩ := order_succ A h
  rw [abs_sub_comm]
  refine hg.2 _ h.1 fun he => hz ?_
  obtain ⟨m,hm⟩ := Isolate.one_index A hg.1
  exact congrArg Nat.succ (((hm l).mp he).trans ((hm k).mp rfl).symm)

lemma IndexGap.weaken (hg : IndexGap d h u i b r) (hs : s ≤ r) :
    IndexGap d h u i b s := fun _ _ h hj => hs.trans (hg _ _ h hj)

lemma Nearby.symm (he : Nearby B B' F G h a r) : Nearby B' B G F h a r := by
  intro j b c ho ho' hl
  rw [abs_sub_comm]
  exact he _ _ _ ho' ho (min_comm b c ▸ hl)

lemma Nearby.gap (he : Nearby B B' F G h a s) (A : Resolution B h (F h))
    (A' : Resolution B' h (G h)) (ho : Ordered B.d h (F h) i b)
    (ho' : Ordered B'.d h (G h) i c) (hg : IndexGap B.d h (F h) i b r)
    (hl : c ≤ 3*a/4) (hr : r ≤ a/2) (hs : s ≤ r/4) :
    IndexGap B'.d h (G h) i c (r/2) := by
  intro j t ht hj
  by_contra! hn
  have hh : c ≤ a := by linarith [(abs_nonneg (t-c)).trans hn.le]
  have hb := he _ _ _ ho ho' (min_le_of_right_le hh)
  have htl : t ≤ a := by linarith [(abs_lt.mp hn).2]
  obtain ⟨l,rfl,rfl⟩ := order_succ A' ht
  have he' := he _ _ _ (order A l) ht (min_le_of_right_le htl)
  have hq := hg _ _ (order A l) hj
  exact hq.not_gt (abs_lt.mpr (by
    constructor <;> linarith [(abs_le.mp he').1,(abs_le.mp he').2,(abs_le.mp hb).1,(abs_le.mp hb).2,
      (abs_lt.mp hn).1,(abs_lt.mp hn).2]))

end Corner.Locality
