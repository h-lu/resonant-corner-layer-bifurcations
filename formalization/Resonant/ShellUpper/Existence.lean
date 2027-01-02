module
public import Resonant.ShellUpper.Barriers

@[expose] public noncomputable section
namespace Corner.ShellUpper
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {N l k n : ℕ} {v : Normal} {d e : Data N} {x y z : E N} {p q : Field N}
  {U R V : Family N} {a b c h r s t L A I : ℝ} {χ : Line} {H : ℕ → ℝ}
open Physical Nonlinear Outside MeanZoom
variable {S : Set (Field N)} {D : Set (E N)} {Λ : Refs N} {u w f g : Field N}
  {B C m θ ε : ℝ} {M : ℕ}

lemma positive (J : Sheet v d S ∅ Λ) (hv : Calibrated v) :
    ∃ c > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ p ∈ S, ∀ x ∈ d.closed,
      2*(c*h) ≤ baseR d ∅ Λ p h x - p x := by
  obtain ⟨a,ha,_,_,he⟩ := MeanSpec.low_region J hv
  refine ⟨a/4,by positivity,?_⟩
  filter_upwards [he,eventually_mem_nhdsWithin] with h ht hh p hp x hx
  have hz : a ≤ zR d ∅ Λ p h x := by
    by_contra! hb
    obtain ⟨_,hy,_⟩ := ht p hp x hx hb.le
    exact hy
  change a ≤ 2 * (baseR d ∅ Λ p h x - p x) / h at hz
  linarith only [(le_div_iff₀ (show 0 < h from hh)).mp hz]

lemma small_step (hc : 0 < c) (hm : 0 < m) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < h ∧ 0 < h^(1+m) ∧ h^(1+m) ≤ c*h ∧ h^2 ≤ c*h := by
  have ht : Tendsto (fun h : ℝ => h^m) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_right nhdsWithin_le_nhds
    simpa only [Real.zero_rpow hm.ne'] using h.rpow_const (Or.inr hm.le)
  filter_upwards [ht.eventually (Iic_mem_nhds hc),Ioo_mem_nhdsGT hc] with h h₁ hh
  have hp := hh.1
  refine ⟨hp,by positivity,?_,by rw [sq]; exact mul_le_mul_of_nonneg_right hh.2.le hp.le⟩
  rw [add_comm,Real.rpow_add_one hp.ne']
  exact mul_le_mul_of_nonneg_right h₁ hp.le

lemma estimate (hh : 0 < h) (hh' : h^2 ≤ a) (he : 0 < ε)
    (hf : SupLE d (residual d U h) ε) (hx : x ∈ d.closed) :
    |Corner.F d h (U h) x| ≤ ε*a := by
  have hh'' := hf x hx
  rw [residual,abs_div,abs_of_pos (sq_pos_of_pos hh)] at hh''
  exact ((div_le_iff₀ (sq_pos_of_pos hh)).mp hh'').trans
    (mul_le_mul_of_nonneg_left hh' he.le)

lemma exist_upper (J : Sheet v d S ∅ Λ) (hv : Calibrated v) (hm : 0 < m) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ p ∈ S, ∃ u, Corner.Upper (d.mean p) h u ∧
      SupLE d (u-baseR d ∅ Λ p h) (h^(1+m)) := by
  obtain ⟨c,hc,he⟩ := positive J hv
  filter_upwards [he,J.smooth,J.res_value (1+m),small_step hc hm] with h ht hs hr hh p hp
  exact between (J.geom hp) hh.1 (hs p hp).1 (mul_pos hc hh.1) hh.2.1 hh.2.2.1
    (ht p hp) (fun _ hx => estimate (d := d.mean p) hh.1 hh.2.2.2 hh.2.1
      (U := baseR d ∅ Λ p) (hr _ hp) hx)

end Corner.ShellUpper
