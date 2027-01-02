module
public import Resonant.Locality.Inner
public import Resonant.Away.Upper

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


def strip (d : Data N) (D : Set (E N)) (r : ℝ) := d.tube D (Icc (-r) r)

lemma low_region (hd : Geometry d) (hv : Calibrated v) (hD : Label d D)
    (hu : Reference v d D U) :
    ∃ a > 0, ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x ∈ d.closed,
      Z d U h x ≤ a → x ∈ strip d D (C*h) := by
  by_contra! hn
  have he : ∀ᶠ a in 𝓝[>] (0:ℝ), ∃ h ∈ Ioo 0 a, ∃ x ∈ d.closed,
      Z d U h x ≤ a ∧ x ∉ strip d D (a⁻¹*h) := by
    filter_upwards [eventually_mem_nhdsWithin] with a ha
    exact ((hn a ha _ (inv_pos.mpr ha)).and_eventually (Ioo_mem_nhdsGT ha)).exists.imp
      fun _ hi => hi.symm
  obtain ⟨a,ha,he⟩ := exists_seq_forall_of_frequently he.frequently
  choose τ hτ X hX hz hbad using he
  let L := Ultrafilter.of (atTop : Filter ℕ)
  have ht := ha.mono_left (Ultrafilter.of_le _)
  have ht' := ht.mono_right nhdsWithin_le_nhds
  have hp : ∀ᶠ i in L, 0 < τ i := Eventually.of_forall fun i => (hτ i).1
  have hh : Tendsto τ L (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨squeeze_zero (fun i => (hτ i).1.le) (fun i => (hτ i).2.le) ht',hp⟩
  obtain ⟨c,hc,C,_,hw⟩ := hu.2.2.1
  have hl : Limited L (fun i => d.q (X i)/τ i) := by
    refine ⟨(1+C)/c,?_⟩
    filter_upwards [hh.eventually hw,hp,ht'.eventually (Iic_mem_nhds zero_lt_one)]
      with i hi hp ha
    rw [abs_div,abs_of_pos hp,le_div_iff₀ hc]
    have he := (hi _ (hX i)).1.trans (hz i)
    rw [weight] at he
    linarith only [he,show a i ≤ 1 from ha,hc]
  obtain ⟨b,y,r,s,V,hs,hxy⟩ := central_scale hd hh (Eventually.of_forall hX) hl
  have h₀ : W₀ v d D y s ≤ 0 := by
    have he := ht'.div_const 2
    rw [zero_div] at he
    apply le_of_tendsto_of_tendsto (V.reference_at hu hs) he
    filter_upwards [hxy] with i hi
    rw [← hi,Pi.sub_apply]
    have h := hz i
    rw [Z,mul_div_assoc] at h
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

end Corner.Locality
