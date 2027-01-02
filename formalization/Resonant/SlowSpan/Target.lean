module
public import Resonant.SlowSpan.Shift

@[expose] public noncomputable section
namespace Corner.SlowSpan
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Quartic
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g w u e : Wave} {a b x y h c r t C A B ε δ ρ η γ z : ℝ} {n m j i k l : ℕ}
  {S : Scale} {σ τ : Bool} {α β : ℂ}

lemma tiny : ∀ᶠ h in 𝓝[>] (0:ℝ), h^9 ≤ h/2 := by
  filter_upwards [quarter 1,Ioc_mem_nhdsGT one_pos] with h hh hp
  have he : h^9 ≤ h^2 := pow_le_pow_of_le_one hp.1.le hp.2 (by decide)
  linarith only [he,hh,hp.1]

lemma low_window (ht : M.toroidal = true) (hw : Waves v M L ψ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ (n m : ℕ) σ, (n:ℝ) ≤ h^(-1/3:ℝ) →
      |L h n m σ| ≤ h^9 →
      |center v h m| ≤ h/2 ∧ MeridianSpan v M h m (h^9) ≤ sector v M h m := by
  filter_upwards [low_center ht hw,tiny] with h he hr n m σ hn hz
  exact ⟨he n m σ hn hz,inclusion (he n m σ hn hz) hr⟩

def Positive (v : Normal) (M : Cylinder) :=
  ∃ c > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ m, Allowed v M h m → |center v h m| ≤ h/2 →
    ∀ u ∈ sector v M h m, 2*(bracket u u).re = 1 →
      ∀ Q, RealQuartic v M h m u Q → c ≤ Q

theorem low (hv : Calibrated v) (hm : ModelSmooth M)
    (ht : M.toroidal = true) (hw : Waves v M L ψ) (hs : SeparateDegrees v M)
    (hp : Positive v M) : LowMeridian v M L := by
  obtain ⟨c,hc,he⟩ := hp
  refine ⟨c,hc,?_⟩
  filter_upwards [he,low_window ht hw,Quartic.low hv hm ht hw hs] with h hf hh ha n m σ hn hz
  obtain ⟨hm,hg,hu⟩ := ha n m σ hn hz
  obtain ⟨hr,hw⟩ := hh n m σ hn hz
  refine ⟨hm,fun u hd he => ?_⟩
  obtain ⟨Q,hQ,_⟩ := hu u hd
  exact ⟨Q,hQ,hf m hg hr u (hw hd) he Q hQ⟩

end Corner.SlowSpan
