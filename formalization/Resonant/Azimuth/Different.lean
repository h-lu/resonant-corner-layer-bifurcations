module
public import Resonant.Azimuth.High

@[expose] public noncomputable section
namespace Corner.Azimuth
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Crossing Meridian
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {F : Bool → Line} {f g : Line} {a b x y h c r s t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
variable {S : Scale} {P : Strip.Bound S M h} {u : Wave} {l k : ℕ}
open Centers
variable {σ τ : Bool}


lemma impossible_shift (hx : Exact v M L h) (hd : m ≠ l)
    (hm : |L h n m σ| < h^2/2) (hl : |L h n l σ| < h^2/2) : False := by
  have he := (abs_sub ..).trans_lt (add_lt_add hm hl)
  rw [hx.shift,abs_mul,abs_of_nonneg (sq_nonneg _)] at he
  have hu := le_mul_of_one_le_right (sq_nonneg h) (distinct hd).1
  linarith

theorem different (hv : Calibrated v) (hm : ModelSmooth M) (ht : M.toroidal = true)
    (hw : Waves v M L ψ) (j : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n m σ i l τ, Hit L h n m σ → Hit L h i l τ → m ≠ l →
      n ≠ i ∧ j < max n i := by
  obtain ⟨C,_,hC⟩ := band ht hw
  let D := 2*C + M.ρ^2 * (j:ℝ)^2
  obtain ⟨k,hk⟩ := exists_nat_gt D
  obtain ⟨a,ha,B,_,hb⟩ := bounds hv.2.2.2.2.1 hm.1 ht hw
  filter_upwards [eventually_mem_nhdsWithin,hC,exact_levels hv hm hw.1,hb,paired ht hw,
    high_of_bounded (L := L) ha B D,many (L := L) ha B (j+k)]
    with h hp he hx hr hf hg hu n m σ i l τ h₁ h₂ hd
  have H : ¬ (n = i ∨ n ≤ j ∧ i ≤ j) := by
    intro H
    have h₃ := he n m σ h₁
    have h₄ := he i l τ h₂
    have hm' : (m:ℝ) ≤ D := bounded_gap hp h₃ h₄ hd H
    have hl' : (l:ℝ) ≤ D := bounded_gap hp h₄ h₃ (Ne.symm hd)
      (H.imp Eq.symm And.symm)
    have hm'' : m < k := by exact_mod_cast hm'.trans_lt hk
    rcases H with rfl|⟨hn,_⟩
    · exact impossible_shift hx hd (hf n m σ h₁ (hg hr n m σ h₁ hm') false)
        (hf n l τ h₂ (hg hr n l τ h₂ hl') false)
    have := hu hr n m σ h₁
    omega
  omega


end Corner.Azimuth
