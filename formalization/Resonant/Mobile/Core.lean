module
public import Resonant.Mobile.Upper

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

namespace Sheet
variable (H : Sheet v S U)
include H

lemma confine : ∃ a > 0, ∃ c > 0,
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ d ∈ S, ∀ D, Label d D → Confined d D (U d D) a c h := by
  obtain ⟨k,hk,C,hC,hw⟩ := H.weights
  obtain ⟨b,hb,ht⟩ := thickness H.smooth (show 0 < (1+C)/k by positivity)
  obtain ⟨c,hc,h⟩ := upper H.smooth H.normal hb
  refine ⟨min 1 c/8,by positivity,b,hb,?_⟩
  filter_upwards [hw,ht,H.leading hb hc,Ioo_mem_nhdsGT one_pos]
    with t hw ht hl hp d hd D hD x hx hz
  have hq : |d.q x| ≤ (1+C)/k*t := by
    rw [← div_le_iff₀ hp.1,le_div_iff₀ hk]
    have h₀ := (hw d hd D hD x hx).1.trans hz
    rw [weight] at h₀
    linarith [min_le_left (1:ℝ) c]
  obtain ⟨y,hy,r,hr,rfl⟩ := ht d hd x hx hq
  refine ⟨y,?_,r,hr,rfl⟩
  by_contra hn
  have hs : |r/t| ≤ b := by
    rw [abs_div,abs_of_pos hp.1,div_le_iff₀ hp.1]
    exact abs_le.mpr hr
  have he := hl _ hd _ hD y hy _ hs
  rw [mul_div_cancel₀ _ hp.1.ne'] at he
  linarith [(abs_le.mp he).1,h _ hd _ hD y hy hn _ hs,min_le_right (1:ℝ) c]

lemma core (G : Sheet v S V) (n : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ d ∈ S, ∀ e ∈ S, ∀ D, CommonLowerJets d e D →
    ∀ x ∈ coreTube d D h, x ∈ d.closed → x ∈ e.closed →
      |Z d (U d D) h x - Z e (V e D) h x| ≤ h^n ∧
      |Virial.drift d (U d D) h x - Virial.drift e (V e D) h x| ≤ h^n := by
  filter_upwards [H.adjusted_bound (n+1),G.adjusted_bound (n+1),H.regular,G.regular,
    Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/4)] with h ha hb hu hw hh d hd e he D hD x hx hc hc'
  obtain ⟨_,hD,hE,hq,hp⟩ := hD
  have p : Linked v d e D (U d D) (V e D) :=
    ⟨H.smooth.1 _ hd,G.smooth.1 _ he,hD,hE,hq,hp,H.reference hd hD,G.reference he hE⟩
  have hA := H.expansion hd hD
  have hB := G.expansion he hE
  have hv := H.normal
  obtain ⟨y,hy,r,hr,rfl⟩ := hx
  let s := r / h
  have he' : h*s = r := mul_div_cancel₀ _ hh.1.ne'
  rw [← he'] at hc hc' ⊢
  have hs : |h*s| ≤ Real.sqrt h := he'.symm ▸ abs_le.mpr hr
  obtain ⟨h₁,h₂⟩ := ha _ hd _ hD _ (p.label.1 hy) _ hs
  obtain ⟨h₃,h₄⟩ := hb _ he _ hE _ (p.label'.1 hy) _ hs
  rw [p.cancel hv hA hB hy (2*(n+1+2)),p.drift hv hA hB (hu _ hd _ hD).2 (hw _ he _ hE).2 hy hc hc' (2*(n+1+2))]
  have hp := hh.1
  have hi := mul_le_mul_of_nonneg_left (show 4*h ≤ 1 by linarith [hh.2]) (pow_nonneg hp.le n)
  exact ⟨(abs_sub ..).trans ((add_le_add h₁ h₃).trans (by rw [pow_succ]; linarith [mul_nonneg (pow_nonneg hp.le n) hp.le])),
    (abs_sub ..).trans ((add_le_add h₂ h₄).trans (by rw [pow_succ]; linarith))⟩

end Sheet

end Corner.Mobile
