module
public import Resonant.Annulus.Term
@[expose] public noncomputable section
namespace Corner.Annulus
open Set Filter Topology Metric
open scoped ContDiff Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 400000
variable {N : ℕ} {d : Data N} {D : Set (E N)} {x y : E N}
  {v : Normal} {p : Pulses N} {U V : Family N} {g f φ ψ : Field N} {χ χ₁ χ₂ : Line}
  {i j n k J : ℕ} {a b c ρ r s t h C L γ ε K P : ℝ}
  {H : ℕ → ℝ} {Y : Set (Field N)} {u w : Controls}

def total (p : Pulses N) (u : Controls) : Field N := fun x => ∑' i, p.term u i x
def prior (p : Pulses N) (u : Controls) (n : ℕ) := ∑ i ∈ Finset.range n, p.term u i
def tail (p : Pulses N) (u : Controls) (n : ℕ) := total p u - prior p u n
def rest (p : Pulses N) (k n : ℕ) := ∑' i, weight p k (i+n)

lemma final_mean (p : Pulses N) (d : Data N) (u : Controls) :
    (p.dataAt d u).p = d.p + total p u := rfl

lemma diff_mean (p : Pulses N) (d : Data N) (u : Controls) (n : ℕ) :
    (p.dataAt d u).p - (p.earlier d u n).p = tail p u n := by
  change d.p + total p u - (d.p + prior p u n) = _
  exact add_sub_add_left_eq_sub ..

lemma sum_est {F : Type} [NormedAddCommGroup F] {v : ℕ → F} {b : ℕ → ℝ}
    (hs : Summable b) (hb : ∀ i, ‖v i‖ ≤ b i) : ‖∑' i, v i‖ ≤ ∑' i, b i := by
  have hv := Summable.of_nonneg_of_le (fun i => norm_nonneg (v i)) hb hs
  exact (norm_tsum_le_tsum_norm hv).trans (hv.tsum_le_tsum hb hs)

namespace Terms
variable (q : Terms p)
include q

lemma partial_reg (u : Controls) (n : ℕ) : ContDiff ℝ ∞ (prior p u n) := by
  have he : prior p u n = fun x => ∑ i ∈ Finset.range n, p.term u i x := by
    funext x; rw [prior,Finset.sum_apply]
  rw [he]
  exact ContDiff.sum fun i _ => q.reg u i

lemma smooth (hu : Box u) : ContDiff ℝ ∞ (total p u) :=
  contDiff_tsum (N := ⊤) (q.reg u) (fun k _ => q.bound k) (fun k i x _ => q.estimate k i x hu)

lemma partial_jet (u : Controls) (k n : ℕ) (x : E N) :
    iteratedFDeriv ℝ k (prior p u n) x =
      ∑ i ∈ Finset.range n, iteratedFDeriv ℝ k (p.term u i) x :=
  iteratedFDeriv_sum_apply (fun i _ => (q.reg u i).contDiffAt.of_le (by simp))

lemma full_jet (hu : Box u) (k : ℕ) (x : E N) :
    iteratedFDeriv ℝ k (total p u) x = ∑' i, iteratedFDeriv ℝ k (p.term u i) x :=
  iteratedFDeriv_tsum_apply (N := ⊤) (q.reg u) (fun j _ => q.bound j)
    (fun j i x _ => q.estimate j i x hu) le_top x

lemma summable (hu : Box u) (x : E N) : Summable fun i => p.term u i x :=
  .of_norm_bounded (q.bound 0) fun i => by simpa only [norm_iteratedFDeriv_zero] using q.estimate 0 i x hu

lemma series_bound (hu : Box u) (k : ℕ) (x : E N) :
    ‖iteratedFDeriv ℝ k (total p u) x‖ ≤ ∑' i, weight p k i := by
  rw [q.full_jet hu]
  exact sum_est (q.bound k) (fun i => q.estimate _ _ _ hu)

lemma tail_reg (hu : Box u) (n : ℕ) : ContDiff ℝ ∞ (tail p u n) :=
  (q.smooth hu).sub (q.partial_reg u n)

lemma tail_jet (hu : Box u) (k n : ℕ) (x : E N) :
    ‖iteratedFDeriv ℝ k (tail p u n) x‖ ≤ rest p k n := by
  have hs : Summable fun i => iteratedFDeriv ℝ k (p.term u i) x :=
    .of_norm_bounded (q.bound k) fun i => q.estimate k i x hu
  rw [tail,iteratedFDeriv_sub_apply ((q.smooth hu).contDiffAt.of_le (by simp))
    ((q.partial_reg u n).contDiffAt.of_le (by simp)),q.full_jet hu,q.partial_jet u,
    ← hs.sum_add_tsum_nat_add n,add_sub_cancel_left]
  exact sum_est ((summable_nat_add_iff n).mpr (q.bound k))
    (fun i => q.estimate k _ x hu)

lemma rest_zero (k : ℕ) : Tendsto (rest p k) atTop (𝓝 0) := by
  have h := (q.bound k).hasSum.tendsto_sum_nat
  have he := tendsto_const_nhds (x := ∑' i, weight p k i) |>.sub h
  rw [sub_self] at he
  refine he.congr fun i => ?_
  rw [← (q.bound k).sum_add_tsum_nat_add i,add_sub_cancel_left]
  rfl

end Terms

end Corner.Annulus
