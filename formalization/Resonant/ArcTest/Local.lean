module
public import Resonant.ArcTest.Gate

@[expose] public noncomputable section
namespace Corner.ArcTest
open Set Filter Topology Metric MeasureTheory TopologicalSpace 
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
open Meridian (positive)
open AngularCut AngularLimit
variable {d g φ : ℝ → ℂ} {F G : Line}
  {a b c x y z t r s l m p q ε δ C L R T : ℝ} {u : ℂ}

lemma off {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : ℝ → Y}
    (hz : ∀ x, x ∉ Icc l r → f x = 0) (hx : x ∉ Icc l r) : deriv f x = 0 := by
  have he : f =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with y hy
    exact hz y hy
  rw [he.deriv_eq,deriv_const']

lemma fixed (ha : 0 < l) (hb : r < period) (hl : l < r)
    (hg : ∀ x, x ∉ Icc l r → g x = 0) (hp : Function.Periodic F period)
    (hf : ∀ x ∈ Icc l r, F =ᶠ[𝓝 x] fun _ => 1) : Fixed F (wrap g) := by
  intro x hx
  let y := toIcoMod positive 0 x
  have hm : y ∈ arc := Ico_subset_Icc_self (toIcoMod_mem_Ico' positive x)
  have he {Y : Type} {f : ℝ → Y} (h : Function.Periodic f period) : f y = f x :=
    h.sub_zsmul_eq _
  have hy : y ∈ Icc l r := by
    by_contra hn
    have ht := wraps ha hb hl hg hm
    rw [← he (periodic g),← he (Strip.deriv_periodic (periodic g)),ht.eq_of_nhds,ht.deriv_eq,
      hg y hn,off hg hn] at hx
    simp at hx
  rw [← he hp,← he (Strip.deriv_periodic hp),(hf y hy).eq_of_nhds,(hf y hy).deriv_eq,deriv_const']
  exact ⟨rfl,rfl⟩

theorem local_test (H : Law C d)
    (ha : 0 < a) (hb : b < period) (hl : a < l) (hr : r < b) (hlr : l < r)
    (hg : ContDiff ℝ ∞ g) (hz : ∀ x, x ∉ Icc l r → g x = 0)
    (ht : ∀ x ∈ arc, ‖g x‖ ≤ T) (hd : ∀ x ∈ Icc a b, ‖d x‖ ≤ L) :
    |AngularCut.test g d| ≤ C*T*L := by
  obtain ⟨F,B,K,hf,hs⟩ := gate ha hb hl hr hlr
  have h₁ : 0 < l := ha.trans hl
  have h₂ := hr.trans hb
  have hc : Carrier.Circular (wrap g) := ⟨smooth h₁ h₂ hlr hg hz,periodic g⟩
  have he (x : ℝ) (hx : x ∈ arc) := wraps h₁ h₂ hlr hz hx
  have hy : AngularCut.test (wrap g) d = AngularCut.test g d := by
    apply congrArg Complex.re
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le positive.le]
    intro x hx
    simp only [(he _ hx).deriv.deriv_eq]
  rw [← hy]
  refine H.2 _ _ K _ hc (fixed h₁ h₂ hlr hz K.per hf) T L
    (fun x hx => by rw [(he x hx).eq_of_nhds]; exact ht x hx) ?_
  intro x hx
  by_cases h : x ∈ Icc a b
  · rw [norm_mul]
    have hf' : ‖complexify F x‖ ≤ 1 := by simpa [complexify] using K.one x
    exact (mul_le_of_le_one_left (norm_nonneg _) hf').trans (hd _ h)
  rw [complexify,hs x hx h,Complex.ofReal_zero,zero_mul,norm_zero]
  exact (norm_nonneg _).trans (hd l ⟨hl.le,hlr.le.trans hr.le⟩)

end Corner.ArcTest
