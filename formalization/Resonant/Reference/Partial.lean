module
public import Resonant.Reference.Shrink

@[expose] public noncomputable section
namespace Corner.RefBuild
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open NormalODE
variable {O S K : Set (E N)} {U V Y Z : E N → Line} {m n : ℤ}
    {p q ρ : Field N} {s σ t : ℝ} {v : Normal} {i j k : ℕ}

variable {f g u w : Family N} {a b c L M : ℝ} {o : Option (Fin N)} {ι : Type}
variable {A B D : ℝ} {l : ℕ} {F G : ℕ → Family N} {θ : Line}

open Finset

def assemble (F G : ℕ → Family N) : Family N :=
  fun h x => F 0 h x + ∑' i, G i h x

lemma Selected.finite (hG : Selected d F G) (hh : 0 < h) :
    ∀ᶠ m in atTop, assemble F G =ᶠ[𝓝 h] F 0 + ∑ i ∈ range m, G i := by
  filter_upwards [hG.local_fin h hh] with m hm
  filter_upwards [hm] with t ht
  ext x
  simp only [assemble,Pi.add_apply,Finset.sum_apply]
  rw [tsum_eq_sum (s := range m)]
  exact fun i hi => congrFun (ht _ (not_lt.mp (mt mem_range.mpr hi))) x

lemma Selected.telescope (hG : Selected d F G) (k : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), (F 0 + ∑ i ∈ range k, G i) =ᶠ[𝓝 h] F k := by
  have hh : ∀ᶠ h in 𝓝[>] (0:ℝ), (F 0 + ∑ i ∈ range k, G i) h = F k h := by
    induction k with
    | zero => simp
    | succ k ih =>
      filter_upwards [ih,hG.eventual k] with h hh he
      rw [sum_range_succ,← add_assoc,Pi.add_apply,hh,he,Pi.sub_apply,add_sub_cancel]
  obtain ⟨a,ha,hs⟩ := (nhdsGT_basis 0).mem_iff.mp hh
  filter_upwards [Ioo_mem_nhdsGT ha] with h hh
  exact (isOpen_Ioo.eventually_mem hh).mono fun _ ht => hs ht

lemma Selected.tail (hG : Selected d F G) (k : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ᶠ m in atTop, (∑ i ∈ Finset.Ico k m, G i) =ᶠ[𝓝 h] assemble F G - F k := by
  filter_upwards [hG.telescope k,small] with h he hh
  filter_upwards [hG.finite hh.1,eventually_ge_atTop k] with m hm hk
  rw [sum_Ico_eq_sub _ hk]
  filter_upwards [he,hm] with t ht ht'
  rw [Pi.sub_apply,Pi.sub_apply,← ht,ht',Pi.add_apply,Pi.add_apply,add_sub_add_left_eq_sub]

lemma weight_total (k : ℕ) : (∑ i ∈ range k, weightN i) + 2 * weightN k = 2 := by
  induction k with
  | zero => norm_num [weightN]
  | succ k ih =>
    rw [sum_range_succ,show weightN (k+1) = weightN k * (1/2) by rw [weightN,weightN,pow_succ]]
    linarith

lemma jet_sum {I : Finset ℕ} {A : ℕ → ℝ}
    (hf : ∀ i ∈ I, FiniteJet K h k (A i) (F i)) :
    FiniteJet K h k (∑ i ∈ I, A i) (∑ i ∈ I, F i) := by
  induction I using Finset.induction_on with
  | empty => simp only [sum_empty]; exact jet_zero ..
  | @insert i I hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (hf _ (mem_insert_self ..)).add (ih fun _ hj => hf _ (mem_insert_of_mem hj))

lemma Selected.tail_bound (hG : Selected d F G) (hh : h ∈ Ioo (0:ℝ) 1)
    (hk : 4*k ≤ l) (hi : 4*i ≤ l) (hm : l ≤ j) :
    FiniteJet d.closed h k (2 * h^i) (∑ n ∈ Finset.Ico l j, G n) := by
  have ht : ∀ n ∈ Finset.Ico l j, FiniteJet d.closed h k (weightN n * h^i) (G n) := by
    intro n hn
    have hl := (Finset.mem_Ico.mp hn).1
    exact ((hG.estimate n h hh.1).down (by omega : k ≤ n/4)).mono
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hh.1.le hh.2.le
        (by omega)) (weightN_pos _).le)
  have hs := jet_sum (A := fun n => weightN n * h^i) ht
  rw [← sum_mul] at hs
  refine hs.mono (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hh.1.le _))
  rw [sum_Ico_eq_sub _ hm]
  have h1 : 0 ≤ ∑ i ∈ range l, weightN i := sum_nonneg fun _ _ => (weightN_pos _).le
  linarith [weight_total j,weightN_pos j]

lemma Selected.tail_stage (hG : Selected d F G) (hk : 4*k ≤ l) (hi : 4*i ≤ l) :
    Stage d.closed expo k i (assemble F G - F l) := by
  apply jet_stage (by norm_num : (0:ℝ) < 2) expo_pos.le
  filter_upwards [hG.tail l,small] with h he hh
  obtain ⟨j,hj,hj'⟩ := (he.and (eventually_ge_atTop l)).exists
  rw [Real.rpow_natCast]
  exact (hG.tail_bound hh hk hi hj').congr (SameJet.of_param hj)

end Corner.RefBuild
