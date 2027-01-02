module
public import Resonant.Quartic.Values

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


lemma small_n (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n : ℕ, (n:ℝ) ≤ h^(-1/3:ℝ) → h*n < δ := by
  have he : Tendsto (fun h : ℝ => h^(2/3:ℝ)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow (by norm_num : (2/3:ℝ) ≠ 0)] using
      (Azimuth.small.rpow_const (.inr (by norm_num : (0:ℝ) ≤ 2/3)))
  filter_upwards [he.eventually (gt_mem_nhds hd),eventually_mem_nhdsWithin] with h hh hp n hn
  change 0 < h at hp
  rw [show (2/3:ℝ) = -1/3+1 by norm_num,Real.rpow_add_one hp.ne',mul_comm] at hh
  exact (mul_le_mul_of_nonneg_left hn hp.le).trans_lt hh

lemma ninth (hh : h ∈ Ioc (0:ℝ) 1) (hw : |L h n m σ| ≤ h^9) :
    Azimuth.Hit L h n m σ :=
  hw.trans (pow_le_pow_of_le_one hh.1.le hh.2 (by decide))

lemma low_momentum (hm : ModelSmooth M) (ht : M.toroidal = true) (hw : Waves v M L ψ)
    (hd : 0 < δ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ (n m : ℕ) σ, (n:ℝ) ≤ h^(-1/3:ℝ) → |L h n m σ| ≤ h^9 →
      |(h*m)^2-v.a| < δ := by
  obtain ⟨C,hC,hu⟩ := Azimuth.band ht hw
  have hp := hm.1
  filter_upwards [eventually_mem_nhdsWithin,Azimuth.small.eventually (gt_mem_nhds zero_lt_one),
    Azimuth.small_pow (k := 2) (by decide) (show 0 < δ/2/C by positivity),
    small_n _ (show 0 < Real.sqrt (δ/2)/M.ρ by positivity),hu] with h hh h₁ he hn hf n m σ hl hz
  change 0 < h at hh
  have hb := (hf n m σ (ninth ⟨hh,le_of_lt h₁⟩ hz)).trans_lt ((lt_div_iff₀' hC).mp he)
  have hk : (meridianK M h n)^2 ≤ δ/2 := by
    rw [meridianK,mul_right_comm]
    exact (Real.le_sqrt (by positivity) (by positivity)).mp ((lt_div_iff₀ hp).mp (hn n hl)).le
  rw [energy_eq,abs_lt] at hb
  rw [abs_lt]
  constructor <;> linarith [sq_nonneg (meridianK M h n)]

lemma span_rapid (hu : u ∈ MeridianSpan v M h m r) : rapidWave u := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨l,_,hm⟩ := hu
    exact hm.1
  | zero => exact zero_rapid
  | add f g _ _ hf hg => exact add_rapid hf hg
  | smul a u _ hf => exact smul_rapid hf a



theorem low (hv : Calibrated v) (hm : ModelSmooth M)
    (ht : M.toroidal = true) (hw : Waves v M L ψ) (hs : SeparateDegrees v M) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ (n m : ℕ) σ, (n:ℝ) ≤ h^(-1/3:ℝ) → |L h n m σ| ≤ h^9 →
      0 < m ∧ Allowed v M h m ∧
      ∀ u ∈ MeridianSpan v M h m (h^9), ∃! Q, RealQuartic v M h m u Q := by
  filter_upwards [Strip.valid hm,low_momentum hm ht hw hv.a_pos,hw.1,hs,eventually_mem_nhdsWithin,
    Azimuth.small.eventually (gt_mem_nhds zero_lt_one)] with h hd he ho hg hp hh n m σ hn hz
  have hm' : 0 < m := by
    by_contra! hm'
    have hu := he n m σ hn hz
    simp [Nat.eq_zero_of_le_zero hm',abs_of_pos hv.a_pos] at hu
  have gap (l : ℕ) (hl : l ≠ m) : Gap v M h l := by
    intro a u hu
    exact lt_of_not_ge fun ha => hl (hg ⟨a,ha,u,hu⟩
      ⟨_,ninth ⟨hp,le_of_lt hh⟩ hz,(ho n m σ).1⟩)
  have R : Allowed v M h m := ⟨hv,hd,gap 0 (by omega),gap (2*m) (by omega)⟩
  exact ⟨hm',R,fun _ hu => R.real (span_rapid hu)⟩


end Corner.Quartic
