module
public import Resonant.Quartic.Split
public import Resonant.Quartic.Complement

@[expose] public noncomputable section
namespace Corner.MeanWindow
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
variable {e d ξ ζ : Wave} {α β γ μ : ℂ}

variable {H T U E : ℝ}

def Center (M : Cylinder) (L : Levels) (H : ℝ) (n m : ℕ) :=
  admissible M m ∧ High H n ∧ meanLevel L H n m = 0

def Separate (v : Normal) (M : Cylinder) := M.toroidal = true → SeparateDegrees v M

lemma near (hv : Calibrated v) (hm : ModelSmooth M) (hw : Waves v M L ψ) (hc : 0 < c) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n m, Center M L h n m → NearEnergy v M L c h n m := by
  have ht : Tendsto (fun h : ℝ => |h*avg (betaZero v M)|) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Azimuth.small.mul_const (avg (betaZero v M))).abs
  filter_upwards [Quartic.mean_energy hv.a_pos hm hw (half_pos hc),
    ht.eventually (gt_mem_nhds (half_pos hc))] with h he ht' n m hn
  refine ⟨hn.1,.inl ?_⟩
  rw [comparison]
  exact (abs_add_le ..).trans (by linarith [he n m hn.1 hn.2.1 hn.2.2])

lemma centered (hv : Calibrated v) (hm : ModelSmooth M) (hw : Waves v M L ψ) (k : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n m, Center M L h n m →
      PairFrame v M L h n m (ψ h n m) ∧ ∀ σ, |L h n m σ| ≤ h^k := by
  obtain ⟨c,hc,_,_,ε,hε,_,_,hu,_,hg,_⟩ := hw.2.2
  obtain ⟨b,hb,hb'⟩ := hg (↑(k+1) : ℝ) (by positivity)
  filter_upwards [eventually_mem_nhdsWithin,Azimuth.small.eventually (gt_mem_nhds hε),
    Azimuth.small.eventually (gt_mem_nhds (show 0 < 2/b by positivity)),
    near hv hm hw hc,hb'] with h hp hh hh' he hf n m hn
  have hr := he n m hn
  have hd := hf n m hr hn.2.1
  rw [Real.rpow_natCast,pow_succ,mul_left_comm] at hd
  refine ⟨(hu h ⟨hp,hh⟩).2 n m hr hn.2.1 |>.1,
    fun σ => (Quartic.copies hn.2.2 hd σ).trans ?_⟩
  change 0 < h at hp
  have h' := (lt_div_iff₀' hb).mp hh'
  linarith only [mul_le_mul_of_nonneg_left h'.le (pow_nonneg hp.le k)]

end Corner.MeanWindow
