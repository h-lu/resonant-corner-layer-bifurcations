module
public import Resonant.Locality.Difference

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


lemma flat_dir (hd : Geometry d) (hs : ∀ᶠ i in R.l, Smooth d.closed (Y i))
    (h₀ : FlatOnSet R (fun _ => d.closed) Y) (h₂ : Spatial R false d 2 Y)
    (j : Fin N) : FlatOnSet R (fun _ => d.closed) (fun i => dir (Y i) j) := by
  intro K
  obtain ⟨C,hC,h⟩ := slope hd (standard j)
  obtain ⟨A,hA,he⟩ := h₂
  obtain ⟨n,hn⟩ := times_power hA K
  have ht : Tendsto (fun i => R.h i^(n+1)) R.l (𝓝[>] (0:ℝ)) := by
    exact tendsto_nhdsWithin_iff.mpr ⟨by simpa using R.zero.pow (n+1),R.pos.mono
      fun _ hi => pow_pos hi _⟩
  have hh : Tendsto (fun i => (4+C)*R.h i) R.l (𝓝 0) :=
    by simpa using R.zero.const_mul (4+C)
  filter_upwards [hs,he,ht.eventually h,hn,h₀ (K+1+((n+1:ℕ):ℝ)),R.pos,
    hh.eventually (Iic_mem_nhds zero_lt_one)] with i hi h₁ h₂ h₃ h₄ hp hl x hx
  refine (h₂ _ hi _ _ h₄ h₁ _ hx).trans ?_
  rw [Real.rpow_add hp,Real.rpow_natCast,← mul_assoc, mul_div_cancel_right₀ _ (pow_pos hp _).ne',
    Real.rpow_add_one hp.ne',pow_succ',mul_assoc (R.h i)]
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₃ hp.le) hC.le
  have ht := mul_le_mul_of_nonneg_left (show (4+C)*R.h i ≤ 1 from hl)
    (Real.rpow_nonneg hp.le K)
  linarith only [hm,ht]

lemma cost_of_flat (he : ∀ᶠ i in R.l, Realizes B (Y i) (p i))
    (h₀ : FlatOnSet R (fun _ => B.d.closed) Y) : Cost R true p := by
  intro K
  filter_upwards [he,h₀ K,R.pos] with i hi hf hp
  rw [ContinuousMap.norm_le _ (Real.rpow_nonneg hp.le _)]
  intro x
  rw [← hi x,Real.norm_eq_abs]
  exact hf _ x.2

lemma interpolate (hs : ∀ᶠ i in R.l, Smooth B.d.closed (Y i))
    (he : ∀ᶠ i in R.l, Realizes B (Y i) (p i)) (h₀ : FlatOnSet R (fun _ => B.d.closed) Y)
    (hb : ∀ k, Spatial R false B.d k Y) (n : ℕ) : Away.Jets R true n p := by
  induction n generalizing Y p with
  | zero => exact cost_of_flat he h₀
  | succ n ih =>
    refine ⟨cost_of_flat he h₀,fun j i => Away.trace B (dir (Y i) j),
      (hs.and he).mono fun _ hi => trace_grad hi.1 hi.2,fun j => ?_⟩
    exact ih (Y := fun i => dir (Y i) j) (hs.mono fun _ hi => dir_smooth hi j)
      (hs.mono fun _ hi => trace_eq B (dir_smooth hi j))
      (flat_dir B.ok hs h₀ (hb 2) j) (fun k => (hb (k+1)).dir_bound hs j)

end Corner.Locality
