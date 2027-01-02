module
public import Resonant.MeanZoom.Recovery
public import Resonant.Locality.Result

@[expose] public noncomputable section
namespace Corner.MeanSpec
open Set Filter Topology Metric MeasureTheory TopologicalSpace Physical Outside
open Nonlinear Folds Reduce Away Locality MeanZoom
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 440000
variable {N : ℕ} {d : Data N} {B : Base N} {x y z : E N}
  {D Ω T : Set (E N)} {S : Set (Field N)} {U V : Family N}
  {v : Normal} {u w f g φ ψ p q : Field N} {i j k n : ℕ} {a b c h r s t L K : ℝ}
  {ι : Type} {R : Regime ι} {α β : ι → ℝ} {Y W F G P Q : ι → Field N}
  {Λ : Refs N} {A : Corner.Jets N} {δ : Line} {I : ι → ℕ}
open Zoom in
lemma low_region (J : Sheet v d S D Λ) (hv : Calibrated v) :
    ∃ a > 0, ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ p ∈ S, ∀ x ∈ d.closed,
      zR d D Λ p h x ≤ a → x ∈ strip d D (C*h) := by
  have hd := J.base
  have hD := J.label
  by_contra! hn
  have he : ∀ᶠ a in 𝓝[>] (0:ℝ), ∃ h ∈ Ioo 0 a, ∃ p ∈ S, ∃ x ∈ d.closed,
      zR d D Λ p h x ≤ a ∧ x ∉ strip d D (a⁻¹*h) := by
    filter_upwards [eventually_mem_nhdsWithin] with a ha
    exact ((hn a ha _ (inv_pos.mpr ha)).and_eventually (Ioo_mem_nhdsGT ha)).exists.imp
      fun _ hi => hi.symm
  obtain ⟨a,ha,he⟩ := exists_seq_forall_of_frequently he.frequently
  choose τ hτ P hP X hX hz hbad using he
  let L := Ultrafilter.of (atTop : Filter ℕ)
  have ht := ha.mono_left (Ultrafilter.of_le _)
  have ht' := ht.mono_right nhdsWithin_le_nhds
  have hp : ∀ᶠ i in L, 0 < τ i := Eventually.of_forall fun i => (hτ i).1
  have hh : Tendsto τ L (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨squeeze_zero (fun i => (hτ i).1.le) (fun i => (hτ i).2.le) ht',hp⟩
  obtain ⟨c,hc,C,_,hw⟩ := J.weights
  have hl : Limited L (fun i => d.q (X i)/τ i) := by
    refine ⟨(1+C)/c,?_⟩
    filter_upwards [hh.eventually hw,hp,ht'.eventually (Iic_mem_nhds zero_lt_one)]
      with i hi hp ha
    rw [abs_div,abs_of_pos hp,le_div_iff₀ hc]
    have he := (hi _ (hP i) _ (hX i)).1.trans (hz i)
    rw [weight] at he
    linarith only [he,show a i ≤ 1 from ha,hc]
  obtain ⟨b,y,r,s,V,hs,hxy⟩ := central_scale hd hh (Eventually.of_forall hX) hl
  have h₀ : W₀ v d D y s ≤ 0 := by
    have he := ht'.div_const 2
    rw [zero_div] at he
    apply le_of_tendsto_of_tendsto (J.reference_at V (P := P) (Eventually.of_forall hP) hs) he
    filter_upwards [hxy] with i hi
    rw [← hi,Pi.sub_apply]
    have h := hz i
    change 2*((seqR d D Λ P τ i - P i) (X i))/τ i ≤ a i at h
    rw [Pi.sub_apply,mul_div_assoc] at h
    linarith
  have hy : y ∈ D := by
    by_contra hy
    rw [W_value hd hD V.base,ite_eq_right hy] at h₀
    exact (mul_pos (Real.rpow_pos_of_pos (hd.positive _ V.base) _) (Away.upper_pos hv _)).not_ge h₀
  have hm := hs.abs.mul ht'
  rw [mul_zero] at hm
  have hi : ∀ᶠ i in L, |r i| ≤ (a i)⁻¹ := by
    filter_upwards [hm.eventually (Iic_mem_nhds zero_lt_one),ht.eventually eventually_mem_nhdsWithin]
      with i hu hp
    rw [← one_div,le_div_iff₀ hp]
    exact hu
  obtain ⟨i,h₁,h₂,h₃,h₄⟩ := (hxy.and ((V.stay hd hD).and
    (hp.and hi))).exists
  refine hbad i ⟨b i,h₂.mpr hy,_,abs_le.mp ?_,h₁⟩
  rw [abs_mul,abs_of_pos h₃,mul_comm]
  exact mul_le_mul_of_nonneg_right h₄ h₃.le



end Corner.MeanSpec
