module
public import Resonant.Locality.Number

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


lemma order_succ (A : Resolution B h u) (hv : Ordered B.d h u i b) :
    ∃ j, i = j+1 ∧ b = A.val j := by
  have hp : 0 < i := by
    obtain ⟨_,m,n,_,_,hm,_⟩ := hv
    exact (Nat.zero_le m).trans_lt hm
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  exact ⟨j,rfl,ordered_unique hv (order A j)⟩

def Nearby (B B' : Base N) (F G : Family N) (h a r : ℝ) :=
  ∀ i b c, Ordered B.d h (F h) i b → Ordered B'.d h (G h) i c →
    min b c ≤ a → |b-c| ≤ r

lemma Nearby.low (he : Nearby B B' F G h a r)
    (A : Resolution B h (F h)) (A' : Resolution B' h (G h)) :
    LowClose B.d B'.d h (F h) (G h) a r := by
  intro i hi
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  exact ⟨_,_,order A j,order A' j,he _ _ _ (order A j) (order A' j)⟩

namespace Bridge
variable (L : Bridge v B B' D U V F G S a) (hS : Along R S)
include L hS

lemma one_sided (ha : a ≤ 1/2) (hf : SliceCut B.d D b c f)
    (hf' : SliceCut B'.d D b c f) (hK : 0 < r) :
    ∀ᶠ i in R.l, ∀ j s t, Ordered B.d (R.h i) (F (R.h i)) j s →
      Ordered B'.d (R.h i) (G (R.h i)) j t → s ≤ a → t ≤ s + R.h i^r := by
  filter_upwards [L.left.regular hS,L.right.regular hS,L.left.number hS ha,R.scale,
    L.transport hS hf (hf'.support L.right.label) (r+width N)]
    with i h₁ h₂ hn hp he j s t ho ho' hs
  obtain ⟨A⟩ := resolution B hp.1 h₁.1
  obtain ⟨A'⟩ := resolution B' hp.1 h₂.1
  obtain ⟨k,rfl,rfl⟩ := order_succ A ho
  have ht := ordered_unique ho' (order A' k)
  rw [ht]
  exact compare A A' hf' L.right.label (hf.support L.left.label) he
    (Real.rpow_pos_of_pos hp.1 _) (Real.rpow_le_one hp.1.le hp.2 hK.le)
    (Real.rpow_le_one hp.1.le hp.2 (width_pos N).le) (Real.rpow_add hp.1 _ _).le hs (hn _ k hs)

lemma nearby (ha : a ≤ 1/2) (K : ℝ) :
    ∀ᶠ i in R.l, Nearby B B' F G (R.h i) a (R.h i^K) := by
  obtain ⟨c,hc,hc'⟩ := exists_between (lt_min B.ok.tube.1 B'.ok.tube.1)
  obtain ⟨b,hb,hb'⟩ := exists_between hc
  obtain ⟨f,hf⟩ := cut B.ok L.left.label hb hb' (lt_min_iff.mp hc').1
  have hf' := L.slice hf (lt_min_iff.mp hc').2
  have hk : 0 < max K 1 := lt_max_of_lt_right one_pos
  filter_upwards [L.one_sided hS ha hf hf' hk,L.symm.one_sided hS ha hf' hf hk,R.scale]
    with i hi hj hp j s t h₁ h₂ h
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_ge hp.1 hp.2 (le_max_left K 1))
  rcases le_total s t with hl|hl
  · rw [min_eq_left hl] at h
    rw [abs_of_nonpos (sub_nonpos.mpr hl)]
    linarith only [hi _ _ _ h₁ h₂ h]
  rw [min_eq_right hl] at h
  rw [abs_of_nonneg (sub_nonneg.mpr hl)]
  linarith only [hj _ _ _ h₂ h₁ h]

lemma low_close (ha : a ≤ 1/2) (K : ℝ) :
    ∀ᶠ i in R.l, LowClose B.d B'.d (R.h i) (F (R.h i)) (G (R.h i)) a (R.h i^K) := by
  filter_upwards [L.nearby hS ha K,L.left.regular hS,L.right.regular hS,R.pos]
    with i hi h₁ h₂ hp
  exact hi.low (resolution B hp h₁.1).some (resolution B' hp h₂.1).some

end Bridge

end Corner.Locality
