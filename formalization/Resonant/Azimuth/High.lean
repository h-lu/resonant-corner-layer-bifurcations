module
public import Resonant.Azimuth.Gap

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


lemma high_of_bounded (ha : 0 < a) (B C : ℝ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), Range L a B h →
      ∀ n m σ, Hit L h n m σ → (m:ℝ) ≤ C → High h n := by
  have hf : Tendsto (fun h : ℝ => h^(2/3:ℝ)+h*C) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow (by norm_num : (2/3:ℝ) ≠ 0)] using
      (small.rpow_const (.inr (by norm_num : (0:ℝ) ≤ 2/3))).add (small.mul_const C)
  filter_upwards [eventually_mem_nhdsWithin,hf.eventually (gt_mem_nhds ha)] with h hp hi hr n m σ hu hm
  change 0 < h at hp
  have hh := hi.trans_le (hr.lower n m σ hu)
  rw [Nat.cast_add,mul_add,show (2/3:ℝ) = -1/3+1 by norm_num,
    Real.rpow_add_one hp.ne',mul_comm _ h] at hh
  exact le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_left hm hp.le]) hp

lemma cross_copy (hb : 0 ≤ b) (he : |L h n m true - L h n m false| ≤ b) (σ τ : Bool) :
    |L h n m σ - L h n m τ| ≤ b := by
  cases σ <;> cases τ <;> simp [hb,he,abs_sub_comm (L h n m false)]

lemma paired (ht : M.toroidal = true) (hw : Waves v M L ψ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n m σ, Hit L h n m σ → High h n → ∀ τ,
      |L h n m τ| < h^2/2 := by
  obtain ⟨c,hc,_,_,_,_,_,_,_,_,hs,_⟩ := hw.2.2
  obtain ⟨b,hb,hf⟩ := hs 3 (by norm_num)
  filter_upwards [eventually_mem_nhdsWithin,hf,small_pow (k := 8) (by decide) hc,
    small_pow (k := 6) (by decide) (by norm_num : (0:ℝ) < 1/4),
    small.eventually (gt_mem_nhds (show 0 < 1/4/b by positivity))]
    with h hp he hu hi hk n m σ hh hn τ
  change 0 < h at hp
  have ht' := he n m ⟨.inl ht,.inr ⟨σ,le_trans hh (le_of_lt hu)⟩⟩ hn
  norm_cast at ht'
  have hd := cross_copy (by positivity) ht' τ σ
  have hz : b*h+h^6 < 1/2 := by linarith [show b*h < 1/4 from (lt_div_iff₀' hb).mp hk]
  have hz' : b*h^3 + h^8 < h^2/2 := by
    linarith only [mul_lt_mul_of_pos_right hz (sq_pos_of_pos hp)]
  have hsum := (add_le_add hd (show |L h n m σ| ≤ h^8 from hh)).trans_lt hz'
  simpa using (abs_add_le (L h n m τ - L h n m σ) (L h n m σ)).trans_lt hsum


end Corner.Azimuth
