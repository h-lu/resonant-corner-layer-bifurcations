module
public import Resonant.Mobile.Thickness

@[expose] public noncomputable section
namespace Corner.Mobile
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 400000
variable {N : ℕ} {d e : Data N} {x y z : E N}
  {D Ω T : Set (E N)} {S : Set (Data N)} {U V : Refs N}
  {v : Normal} {u w f g φ ψ p q : Field N} {i j k n : ℕ} {a b c h r s t L K ε : ℝ}
  {Y : Directions N} {A : Corner.Jets N} {χ χb δ : Line} {Φ Ψ : E N → E N}
variable {ι : Type} {l : Filter ι} {P Q : ι → E N → E N} {X : ι → E N}
  {B : ι → Data N}
open Physical Outside
open Locality

structure Sheet (v : Normal) (S : Set (Data N)) (U : Refs N) where
  smooth : SmoothCompactData S
  normal : Calibrated v
  directions : Directions N
  jets : Corner.Jets N
  bounds : ∃ χ χb b, ReferenceBounds v S directions U jets χ χb b

namespace Sheet
variable (H : Sheet v S U)

lemma common : CommonRegularity S H.directions U H.jets := by
  obtain ⟨_,_,_,hr⟩ := H.bounds
  exact hr.1.1

include H in
lemma reference (hd : d ∈ S) (hD : Label d D) : Reference v d D (U d D) := by
  obtain ⟨_,_,_,hr⟩ := H.bounds
  exact (hr.1.2.1 d hd D hD).1

lemma expansion (hd : d ∈ S) (hD : Label d D) : Expansion v d D (U d D) (H.jets d D) := by
  obtain ⟨_,_,_,hr⟩ := H.bounds
  exact (hr.1.2.1 d hd D hD).2.1

lemma weights : UniformWeights S H.directions U := by
  obtain ⟨_,_,_,hr⟩ := H.bounds
  exact hr.2.2.1

lemma potential : UniformPotential S H.directions U := by
  obtain ⟨_,_,_,hr⟩ := H.bounds
  exact hr.2.2.2.1

lemma uniform : UniformExpansion S H.directions U H.jets := by
  obtain ⟨_,_,_,hr⟩ := H.bounds
  exact hr.2.2.2.2.2.1

include H

lemma regular : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ d ∈ S, ∀ D, Label d D →
    RegularReferenceAt d (U d D) h ∧ Virial.Regular d (U d D) h := by
  filter_upwards [H.common,self_mem_nhdsWithin] with h hs hh d hd D hD
  have hr := (hs d hd D hD).1
  refine ⟨hr,fun x hx => ?_⟩
  have hp := ((H.smooth.1 _ hd).mean_smooth _ hx).comp (f := Prod.snd) (h,x) contDiffAt_snd
  exact ((contDiffAt_const.mul ((hr.2 _ hx).sub hp)).div contDiffAt_fst
    (show 0 < h from hh).ne').of_le (by simp)

lemma error_rate (n i k : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ d ∈ S, ∀ D, Label d D → ∀ y ∈ d.surface, ∀ s, |h*s| ≤ Real.sqrt h →
      |iteratedDeriv k (fun u => logD i (fun a => jetError d (U d D) (H.jets d D) (2*(n+1)) a y u) h) s| ≤ h^n := by
  obtain ⟨C,hC,hb⟩ := H.uniform (2*(n+1)) i 0 k
  have ht : Tendsto (fun h : ℝ => C * 2^(n+1+1) * h) (𝓝[>] 0) (𝓝 0) :=
    by simpa using (continuousAt_id (x := (0:ℝ))).continuousWithinAt (s := Ioi 0)
      |>.const_mul (C * 2^(n+1+1)) |>.tendsto
  filter_upwards [hb,ht.eventually (Iic_mem_nhds zero_lt_one),Ioo_mem_nhdsGT one_pos]
    with h he ha hh d hd D hD y hy s hs
  have hp : 0 < h := hh.1
  have hx := (he _ hd D hD y hy s hs).2.1
  simp only [covNorm,cov,Finset.univ_unique,Finset.sum_singleton,Real.sqrt_sq_eq_abs] at hx
  refine hx.trans ?_
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (order_rate hp hh.2.le hs _) hC.le).trans ?_
  rw [pow_succ]
  exact (show C * (h^n*h*2^(n+1+1)) = C*2^(n+1+1)*h * h^n by ring).trans_le
    (mul_le_of_le_one_left (pow_nonneg hp.le _) ha)

lemma adjusted_bound (n : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ d ∈ S, ∀ D, Label d D → ∀ y ∈ d.surface, ∀ s, |h*s| ≤ Real.sqrt h →
      |jetError d (U d D) (H.jets d D) (2*(n+2)) h y s| ≤ h^n ∧
      |Locality.adjusted d (U d D) (H.jets d D) (2*(n+2)) h y s| ≤ 2*h^n := by
  filter_upwards [H.error_rate (n+1) 0 0,H.error_rate (n+1) 1 0,
    H.error_rate (n+1) 0 1,Ioo_mem_nhdsGT one_pos] with h hz ha hb hp d hd D hD y hy s hs
  have h₀ := hz _ hd _ hD _ hy _ hs
  have h₁ := ha _ hd _ hD _ hy _ hs
  have h₂ := hb _ hd _ hD _ hy _ hs
  simp only [logD,iteratedDeriv_zero,Real.exp_zero,mul_one,iteratedDeriv_one] at h₀ h₁ h₂
  have hi := hp.1
  have hh := pow_le_pow_of_le_one hi.le hp.2.le (Nat.le_succ n)
  refine ⟨h₀.trans hh,?_⟩
  unfold Locality.adjusted logD
  rw [iteratedDeriv_one,two_mul (h^n)]
  refine (abs_sub ..).trans (add_le_add (h₁.trans hh) ?_)
  rw [abs_mul]
  exact (mul_le_mul (sqrt_bound hi hp.2.le hs).2 h₂ (abs_nonneg _) (by positivity)).trans_eq
    (by rw [pow_succ',inv_mul_cancel_left₀ hi.ne'])

end Sheet

end Corner.Mobile
