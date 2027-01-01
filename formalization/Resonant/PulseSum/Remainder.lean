module
public import Resonant.PulseSum.Partial

@[expose] public noncomputable section
namespace Corner.PulseSum
open Set Filter Topology Metric
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open RefBuild PulseScale
variable {N n i j k l : ℕ} {ι : Type} {K O S : Set (E N)} {x y : E N}
  {ρ p q : Field N} {a b c h r s t A B C : ℝ} {o : Option (Fin N)}
  {u v : Family N}
open PulseBatch
variable {f g w z : Batch ι N} {α : PulseBatch.Letter N} {e : ι}
variable {F G : ℕ → Batch ι N} {θ : Line} {m : ℕ} {δ : ℕ → ℝ}

open Finset

lemma Jet.sum {I : Finset ℕ} {A : ℕ → ℝ} (hf : ∀ i ∈ I, Jet K h k (A i) (F i)) :
    Jet K h k (∑ i ∈ I, A i) (∑ i ∈ I, F i) := by
  induction I using Finset.induction_on with
  | empty => simp only [sum_empty]; exact zero_jet ..
  | @insert i I hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (hf _ (mem_insert_self ..)).add (ih fun _ hj => hf _ (mem_insert_of_mem hj))

lemma Choice.tail_bound (hc : Choice K ρ F θ δ) (hh : h ∈ Ioo (0:ℝ) 1)
    (hk : k ≤ l) (hi : i ≤ l) (hm : m ≤ l) (hj : l ≤ j) (hx : x ∈ K) :
    Jet {x} h k (2 * h^i * |ρ x|^m) (∑ n ∈ Finset.Ico l j, terms θ δ F n) := by
  have ht : ∀ n ∈ Finset.Ico l j,
      Jet {x} h k (weightN n * h^i * |ρ x|^m) (terms θ δ F n) := by
    intro n hn
    have hl := (Finset.mem_Ico.mp hn).1
    exact ((hc.bound n h hh.1 m (hm.trans hl) x hx).down (hk.trans hl)).mono
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hh.1.le hh.2.le (hi.trans hl)) (weightN_pos _).le) (by positivity))
  have hs := Jet.sum (A := fun n => weightN n * h^i * |ρ x|^m) ht
  rw [← sum_mul,← sum_mul] at hs
  refine hs.mono (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
    (pow_nonneg hh.1.le _)) (by positivity))
  rw [sum_Ico_eq_sub _ hj]
  have h1 : 0 ≤ ∑ i ∈ range l, weightN i := sum_nonneg fun _ _ => (weightN_pos _).le
  linarith [weight_total j,weightN_pos j]

lemma Differences.telescope (hf : Differences K ρ F) (hl : l ≤ j) :
    Fast K ρ ((l:ℝ)+3) (F j - F l) := by
  induction hl with
  | refl => rw [sub_self]; exact zero_fast _ _ _
  | @step j h ih =>
    rw [← sub_add_sub_cancel _ (F j)]
    exact ((hf j).lower (by gcongr; exact h)).add ih

lemma Choice.partial_remainder (hc : Choice K ρ F θ δ) (hf : Differences K ρ F) (n : ℕ) :
    Fast K ρ ((n:ℝ)+2) (assemble θ δ F - F n) := by
  intro k
  apply Jets.grade
  intro m
  let l := n+k+m+2
  have he := threshold (hf.telescope (l := n) (j := l) (by unfold l; omega))
    (b := (n:ℝ)+2) (by linarith) one_pos k m
  refine ⟨2+1,by norm_num,?_⟩
  filter_upwards [he,hc.tail l,small] with h he ht hh x hx
  obtain ⟨j,hj,hs⟩ := (ht.and (eventually_ge_atTop l)).exists
  have hb := hc.tail_bound hh (k := k) (i := n+2) (m := m) (l := l)
    (by unfold l; omega) (by unfold l; omega) (by unfold l; omega) hs hx
  have hg := hb.congr (g := assemble θ δ F - F l) (fun e t y hy =>
    hj e t y (show y ∈ K from (mem_singleton_iff.mp hy).symm ▸ hx))
  have hu := hg.add (he x hx)
  rw [sub_add_sub_cancel,← Real.rpow_natCast h (n+2),Nat.cast_add,Nat.cast_ofNat,
    ← add_mul,← add_mul] at hu
  exact hu

lemma Choice.remainder (hc : Choice K ρ F θ δ) (hf : Differences K ρ F) (n : ℕ) :
    Fast K ρ ((n:ℝ)+3) (assemble θ δ F - F n) := by
  have he := hc.partial_remainder hf (n+1)
  rw [show ((n+1:ℕ):ℝ)+2 = (n:ℝ)+3 by push_cast; ring] at he
  rw [← sub_add_sub_cancel _ (F (n+1))]
  exact he.add (hf n)


end Corner.PulseSum
