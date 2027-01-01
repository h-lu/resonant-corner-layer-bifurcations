module
public import Resonant.Locality.Coordinates
public import Resonant.Zoom.Reference

@[expose] public noncomputable section
namespace Corner.Locality
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open MeasureTheory TopologicalSpace Physical Outside Zoom
open scoped RealInnerProductSpace
variable {N : ℕ} {d e : Data N} {x y z : E N} {D Ω : Set (E N)} {U V : Family N}
  {v : Normal} {u w f g : Field N} {A B : Coeff N} {i j k n : ℕ} {a b c h r s t : ℝ}
  {ι : Type} {l : Filter ι}

open Flatten
variable {τ : ι → ℝ} {X : ι → E N} {Y : ι → E N} {σ : ι → ℝ}

def stateAt (d : Data N) (U : Family N) (h : ℝ) (x : E N) := (U h x - d.p x) / h
def cutoff (A : Coeff N) (k : ℕ) (h : ℝ) (y : E N) (s : ℝ) :=
  ∑ i ∈ Finset.range k, h^i * A i y s

lemma expansion0 (hA : Expansion v d D U A) (k : ℕ) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ y ∈ d.surface, ∀ s, |h*s| ≤ Real.sqrt h →
      |jetError d U A k h y s| ≤ C*h^(k+1) * (Real.sqrt (1+s^2))^(k+2) := by
  obtain ⟨C,hC,h⟩ := hA.2.2.2 k 0 0 0
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with h he y hy s hs
  simpa only [covNorm,cov,iteratedDeriv_zero,logD,Real.exp_zero,mul_one,Finset.univ_unique,
    Finset.sum_singleton,Real.sqrt_sq_eq_abs] using he y hy s hs

lemma coefficient (hA : Expansion v d D U A) (k : ℕ) (hy : y ∈ d.surface)
    (hY : Tendsto Y l (𝓝 y)) (hs : Tendsto σ l (𝓝 s))
    (hmem : ∀ᶠ i in l, Y i ∈ d.surface) (hh : Tendsto τ l (𝓝[>] 0)) :
    Tendsto (fun i => (stateAt d U (τ i) (d.atR (Y i) (τ i * σ i)) -
      cutoff A k (τ i) (Y i) (σ i)) / (τ i)^k) l (𝓝 (A k y s)) := by
  obtain ⟨C,hC,h⟩ := expansion0 hA k
  have h₁ : Tendsto (fun i => A k (Y i) (σ i)) l (𝓝 (A k y s)) :=
    (hA.2.1 k y hy s).continuousAt.tendsto.comp (hY.prodMk_nhds hs)
  have h₂ : Tendsto (fun i => C*τ i*(Real.sqrt (1+σ i^2))^(k+2)) l (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using
      ((hh.mono_right nhdsWithin_le_nhds).const_mul C).mul (((hs.pow 2).const_add 1).sqrt.pow (k+2))
  have h₃ : Tendsto (fun i => jetError d U A k (τ i) (Y i) (σ i) / (τ i)^k) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h₂
    filter_upwards [hh.eventually h,hmem,short_scaled hh hs,hh.eventually eventually_mem_nhdsWithin]
      with i hi hm ht hp
    have hτ : 0 < τ i := hp
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (pow_pos hτ k),div_le_iff₀ (pow_pos hτ k)]
    exact (hi _ hm _ ht).trans_eq (by ring)
  have he := (h₃.div_const 2).add h₁
  rw [zero_div,zero_add] at he
  apply he.congr'
  filter_upwards [hh.eventually eventually_mem_nhdsWithin] with i hp
  have hτ : 0 < τ i := hp
  rw [jetError,Z,Finset.sum_range_succ,cutoff,stateAt]
  field_simp
  ring
end Corner.Locality
