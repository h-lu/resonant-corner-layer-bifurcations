module
public import Resonant.TorusJet.Reduction
public import Resonant.Strip.Multiplier

@[expose] public noncomputable section
namespace Corner.Quartic
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Crossing Meridian
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g w : Wave} {a b x y h c r t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
variable {S : Scale} {P : Strip.Bound S M h} {u : Wave} {l k : ℕ}
open Centers
variable {σ τ : Bool}
variable {p q : ℝ} {s : ℂ}


lemma high_escape (j : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n, High h n → j ≤ n := by
  have hu := tendsto_rpow_neg_nhdsGT_zero (by norm_num : (-1/3:ℝ) < 0)
  filter_upwards [hu.eventually (eventually_ge_atTop (j:ℝ))] with h he n hn
  exact_mod_cast le_trans he hn

lemma mean_energy (ha : 0 < v.a) (hm : ModelSmooth M) (hw : Waves v M L ψ) (hc : 0 < c) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n m, admissible M m → High h n → meanLevel L h n m = 0 →
      |energy v M n m h| < c := by
  obtain ⟨ε,r,B,R⟩ := control ha hw
  obtain ⟨δ,hd,_,hk⟩ := distance_small ha hc zero_lt_one
  obtain ⟨η,he,j,hj⟩ := R.locate ha hm.1 hd.1
  filter_upwards [high_escape j,eventually_mem_nhdsWithin,
    Azimuth.small.eventually (gt_mem_nhds R.interval)] with h hn hp hh n m h₁ h₂ h₃
  obtain ⟨hu,hs⟩ := hj n m ((hn n h₂).trans (Nat.le_add_right ..)) h₁
  have hb := (hs false).mid (hs true)
  have hrel := hb.relative hu rfl rfl he ⟨hp,hh⟩ h₃
  rw [reference,div_div_eq_mul_div] at hrel
  rw [← ShapeGraph.main_eq]
  exact ShapeGraph.close_to_main ha hd hk hrel

lemma mean_near (hv : Calibrated v) (hm : ModelSmooth M)
    (ht : M.toroidal = true) (hw : Waves v M L ψ) (hc : 0 < c) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n m, High h n → meanLevel L h n m = 0 →
      NearEnergy v M L c h n m := by
  filter_upwards [mean_energy hv.a_pos hm hw hc] with h he n m hn hz
  refine ⟨.inl ht,.inl ?_⟩
  rw [ShapeGraph.comparison (hw.2.1 ht) rfl,ShapeGraph.main_eq]
  exact (he n m (.inl ht) hn hz).le


end Corner.Quartic
