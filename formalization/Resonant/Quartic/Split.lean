module
public import Resonant.Quartic.Mean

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


lemma copies (he : meanLevel L h n m = 0) (hb : |L h n m true - L h n m false| ≤ a)
    (σ : Bool) : |L h n m σ| ≤ a/2 := by
  rw [meanLevel] at he
  rw [abs_le] at hb ⊢
  cases σ <;> constructor <;> linarith

lemma pair_center (hv : Calibrated v) (hm : ModelSmooth M)
    (ht : M.toroidal = true) (hw : Waves v M L ψ) (k : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n m, High h n → meanLevel L h n m = 0 →
      PairFrame v M L h n m (ψ h n m) ∧ ∀ σ, |L h n m σ| ≤ h^k := by
  obtain ⟨c,hc,_,_,ε,hε,_,_,hu,_,hg,_⟩ := hw.2.2
  obtain ⟨b,hb,hb'⟩ := hg (↑(k+1) : ℝ) (by positivity)
  filter_upwards [eventually_mem_nhdsWithin,Azimuth.small.eventually (gt_mem_nhds hε),
    Azimuth.small.eventually (gt_mem_nhds (show 0 < 2/b by positivity)),
    mean_near hv hm ht hw hc,hb'] with h hp hh hh' he hf n m hn hz
  have hr := he n m hn hz
  have hd := hf n m hr hn
  rw [Real.rpow_natCast,pow_succ,mul_left_comm] at hd
  refine ⟨(hu h ⟨hp,hh⟩).2 n m hr hn |>.1,fun σ => (copies hz hd σ).trans ?_⟩
  change 0 < h at hp
  have h' := (lt_div_iff₀' hb).mp hh'
  linarith only [mul_le_mul_of_nonneg_left h'.le (pow_nonneg hp.le k)]

def Gap (v : Normal) (M : Cylinder) (h : ℝ) (m : ℕ) :=
  ∀ l u, CMode v M h m l u → h^8 < |l|

lemma Gap.regular (hg : Gap v M h m) : ¬ ∃ u, CMode v M h m 0 u := by
  rintro ⟨u,hu⟩
  have h₀ := hg 0 u hu
  rw [abs_zero] at h₀
  exact (by positivity : 0 ≤ h^8).not_gt h₀

lemma gaps (hv : Calibrated v) (hm : ModelSmooth M)
    (ht : M.toroidal = true) (hw : Waves v M L ψ) (hs : SeparateDegrees v M) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n m, CenterAt L h n m →
      PairFrame v M L h n m (ψ h n m) ∧ ∀ i, i ≠ m → Gap v M h i := by
  filter_upwards [hs,pair_center hv hm ht hw 8,hw.1] with h hd hf ho n m he
  obtain ⟨h₁,h₂⟩ := hf n m he.1 he.2.2
  refine ⟨h₁,fun i hi l u hu => lt_of_not_ge fun hl => hi ?_⟩
  exact hd ⟨l,hl,u,hu⟩ ⟨_,h₂ false,(ho n m false).1⟩


end Corner.Quartic
