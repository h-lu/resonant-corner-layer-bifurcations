module
public import Resonant.PulseSum.Finite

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

lemma shrink (hf : Decay K ρ a f) (ha : b < a) (hc : 0 < C) (m : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ e, ∀ x ∈ K, |f e 0 h x| ≤ C * h^b * |ρ x|^m := by
  obtain ⟨B,hB,hf⟩ := hf m
  filter_upwards [hf,small,(small_rpow (sub_pos.mpr ha)).eventually
    (gt_mem_nhds (div_pos hc hB))] with h ht hh he e x hx
  have hb : B*h^(a-b) ≤ C := (lt_div_iff₀' hB).mp he |>.le
  have hu := mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hh.1.le b)
  rw [mul_assoc,← Real.rpow_add hh.1,sub_add_cancel] at hu
  exact (ht e _ hx).trans (mul_le_mul_of_nonneg_right hu (by positivity))

lemma threshold (hf : Fast K ρ a f) (ha : b < a) (hc : 0 < C) (k m : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x ∈ K, Jet {x} h k (C * h^b * |ρ x|^m) f := by
  induction k generalizing f with
  | zero =>
    filter_upwards [hf.ready,shrink hf.decay ha hc m] with h hs hb x hx
    refine ⟨fun e t y hy => ?_,fun e y hy => ?_⟩
    · rw [mem_singleton_iff.mp hy]
      exact hs e t x hx
    rw [mem_singleton_iff.mp hy]
    exact hb e x hx
  | succ k ih =>
    have ht : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ α, ∀ x ∈ K,
        Jet {x} h k (C * h^b * |ρ x|^m) (act α f) := by
      rw [eventually_all]
      exact fun α => ih (hf.act α)
    filter_upwards [ih hf,ht] with h hh he x hx using ⟨hh x hx,fun α => he α x hx⟩

lemma all_thresholds (hf : Fast K ρ a f) (ha : b < a) (hc : 0 < C) (k : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ m ≤ k, ∀ x ∈ K, Jet {x} h k (C * h^b * |ρ x|^m) f := by
  have ht : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ m : Fin (k+1), ∀ x ∈ K,
      Jet {x} h k (C * h^b * |ρ x|^m.val) f := by
    rw [eventually_all]
    exact fun m => threshold hf ha hc k m.val
  exact ht.mono fun _ he m hm => he ⟨m,Nat.lt_succ_of_le hm⟩

def Jets (K : Set (E N)) (ρ : Field N) (k : ℕ) (a : ℝ) (f : Batch ι N) :=
  ∀ m : ℕ, ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x ∈ K, Jet {x} h k (C * h^a * |ρ x|^m) f

lemma Jets.grade (hf : Jets K ρ k a f) : Grade K ρ k a f := by
  induction k generalizing f with
  | zero =>
    obtain ⟨_,_,hh⟩ := hf 0
    refine ⟨hh.mono fun _ he e t x hx => (he _ hx).1 e t x rfl,fun m => ?_⟩
    obtain ⟨C,hC,hb⟩ := hf m
    exact ⟨C,hC,hb.mono fun _ he e x hx => (he _ hx).2 e x rfl⟩
  | succ k ih =>
    refine ⟨ih (fun m => ?_),fun α => ih (fun m => ?_)⟩
    · obtain ⟨C,hC,hb⟩ := hf m
      exact ⟨C,hC,hb.mono fun _ he x hx => (he _ hx).1⟩
    obtain ⟨C,hC,hb⟩ := hf m
    exact ⟨C,hC,hb.mono fun _ he x hx => (he _ hx).2 α⟩


end Corner.PulseSum
