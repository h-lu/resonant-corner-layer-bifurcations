module
public import Resonant.SmallRoot.Pair
public import Resonant.CubicDecay.Plane

@[expose] public noncomputable section
namespace Corner.SmallRoot
open Set Filter Topology MeasureTheory Meridian
open scoped Classical ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 460000
open CenterRank (single)
open BandRank (Slice box)
open BlockDegree (Ready Narrow Enough)
open Away (Regime)
open Centers (admissible)
variable {k n m j p : ℕ} {x y : E k} {a b c h t ε K J T S δ ρ C : ℝ}
  {v : Normal} {M : Cylinder} {A : Set ℝ} {L : Levels} {ψ : Traveling} {σ : Bool}
  {e : Fin k → Packet 1} {u w z : Packet 1} {l : ℤ} {f g : Wave} {α β : ℂ}
  {ι : Type} {R : Regime ι} {Z : ℕ → ℝ}

def Oscillates (M : Cylinder) (L : Levels) (ψ : Traveling) :=
  ∀ K : ℝ, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n σ, |L h n 0 σ| ≤ h^9 →
    CubicDecay.Bound M h (ψ h n 0) (h^K)

lemma one (H : CenterRank.Selected v M L ψ h n 0 A) (hz : (0:ℝ) ∈ A)
    (hε : 0 ≤ ε) (hb : CubicDecay.Bound M h (ψ h n 0) ε)
    (hp : h^(9:ℝ) ≤ b/4)
    (hq : ∀ α, ∃ Q, OneQuartic v M h (ψ h n 0) α Q ∧ |Q-b*‖α‖^4| ≤ b/2*‖α‖^4) :
    Ready v M h A ε := by
  obtain ⟨P⟩ := H.system
  obtain ⟨e,he,_⟩ := PacketFrame.basis P H.one_count
  refine BlockDegree.of_lower P he H.cc.valid.hp hz hε (fun x hx j hj => ?_) (fun x hx j hj => ?_)
  · obtain ⟨α,ha,h₃,_⟩ := CenterBlocks.plane_coefficients H he hj
    have hα : ‖α‖ ≤ 1 := by nlinarith [norm_nonneg x]
    rw [h₃,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 3)]
    exact (div_le_self (abs_nonneg _) (by norm_num)).trans
      ((Complex.abs_re_le_norm _).trans (hb _ hα))
  obtain ⟨α,ha,_,hu⟩ := CenterBlocks.plane_coefficients H he hj
  obtain ⟨Q,hQ,hc⟩ := hq α
  rw [(H.cc.one α).unique hQ hu] at hc
  have he := CenterBlocks.formula ha hc
  rw [hx,one_pow] at he
  linarith [abs_le.mp he]

lemma ninth (hh : 0 < h ∧ h ≤ 1) (hT : 10 ≤ T) (ha : |a| ≤ h^(T+1)) :
    |a| ≤ h^9 := ha.trans (power hh (by linarith : 10 ≤ T+1))

lemma zero (hv : Calibrated v) (hM : ModelSmooth M) (hw : Waves v M L ψ)
    (hs : MeanWindow.Separate v M) (ho : OnePair v M L ψ) (hd : Oscillates M L ψ)
    (hT : 10 ≤ T) (K : ℝ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n σ, |L h n 0 σ| ≤ h^(T+1) → Ready v M h (box h T) (h^K) := by
  obtain ⟨b,⟨_,_,_,_,_,hb⟩,hq⟩ := ho
  obtain ⟨δ,hδ,he⟩ := hq (b/2) (by positivity)
  have hz := Azimuth.small.rpow_const (Or.inr (by norm_num : (0:ℝ) ≤ 9))
  rw [Real.zero_rpow (by norm_num : (9:ℝ) ≠ 0)] at hz
  filter_upwards [he,hz.eventually (Iic_mem_nhds (show 0 < b/4 by positivity)),
    hd K,Quartic.momentum hv.a_pos hM hw hδ,Azimuth.small.eventually (Iic_mem_nhds hδ),
    pairs hv hM hw hs hT,eventually_mem_nhdsWithin,Azimuth.small.eventually (Iic_mem_nhds one_pos)]
    with h hi h₀ ht hm hh hr hp h₁ n σ ha
  change 0 < h at hp
  have h₉ := ninth ⟨hp,h₁⟩ hT ha
  have step : h^9 ≤ δ*h := (pow_le_pow_of_le_one hp.le h₁ (by decide : 2 ≤ 9)).trans
    (by nlinarith)
  have hv := (hm n σ (h₉.trans step)).2
  have H := hr _ _ σ (.inr rfl) hv ha
  refine one H (abs_le.mp (by rw [abs_zero]; positivity)) (Real.rpow_nonneg hp.le _)
    (ht _ σ h₉) h₀ (hi _ H.cc.index fun τ => ?_)
  exact ((abs_le.mpr (H.included τ)).trans (power ⟨hp,h₁⟩ hT)).trans step

end Corner.SmallRoot
