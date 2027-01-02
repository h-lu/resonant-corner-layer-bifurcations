module
public import Resonant.LevelDrift.Labels

@[expose] public noncomputable section
namespace Corner.LevelDrift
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

open Away
variable {ι : Type} {R : Regime ι} {τ₁ μ₁ : ι → ℝ} {n₁ m₁ : ι → ℕ} {σ₁ : ι → Bool}
  {F : Line}
variable {j₁ d₁ : ι → ℕ}
open RankOne (across range_fst over_iff)
open Isolate (move)

lemma central (hv : Calibrated v) (hm : ModelSmooth M) (hw : Waves v M L ψ)
    (hc : ∀ᶠ i in R.l, MeanWindow.Center M L (R.h i) (n₁ i) (m₁ i))
    (σ : Bool) :
    Cost R true (fun i => L (R.h i) (n₁ i) (m₁ i) σ) := by
  intro K
  obtain ⟨j,hj⟩ := exists_nat_gt K
  filter_upwards [hc,R.down.eventually (MeanWindow.centered hv hm hw j),R.scale] with i hi he hs
  refine ((he _ _ hi).2 σ).trans ?_
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge hs.1 hs.2 hj.le

lemma reverse (ht : Tendsto τ₁ R.l (𝓝 0)) (i : ι) :
    timeH ((Isolate.move ht).h i) (-τ₁ i) = R.h i := by
  change R.h i * Real.exp (τ₁ i) * Real.exp (-τ₁ i) = _
  rw [mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]

lemma increase (hv : Calibrated v) (hm : ModelSmooth M) (hw : Waves v M L ψ)
    (hc : ∀ᶠ i in R.l, MeanWindow.Center M L (R.h i) (n₁ i) (m₁ i))
    (ht : Tendsto τ₁ R.l (𝓝 0)) (hδ : 0 < δ) :
    ∀ᶠ i in R.l, ∀ σ, |L (timeH (R.h i) (τ₁ i)) (n₁ i) (m₁ i) σ -
      L (R.h i) (n₁ i) (m₁ i) σ - 2*v.a*τ₁ i| ≤ δ*|τ₁ i| := by
  have ht' : Tendsto (fun i => -τ₁ i) (Isolate.move ht).l (𝓝 0) := by simpa using! ht.neg
  have h := speed (R := Isolate.move ht) (n₁ := n₁) (m₁ := m₁) (σ₁ := fun _ => false)
    hw ht' (hc.mono fun _ h => h.1) (by
      simp_rw [reverse ht]
      exact Isolate.flat_zero (R := R) (central hv hm hw hc false)) hδ
  filter_upwards [h] with i hi σ
  have hh := hi σ
  rw [reverse ht,abs_neg,← abs_neg] at hh
  rw [← show -(L (R.h i) (n₁ i) (m₁ i) σ -
    L (timeH (R.h i) (τ₁ i)) (n₁ i) (m₁ i) σ - 2*v.a*(-τ₁ i)) =
      L (timeH (R.h i) (τ₁ i)) (n₁ i) (m₁ i) σ - L (R.h i) (n₁ i) (m₁ i) σ - 2*v.a*τ₁ i by ring]
  exact hh


lemma near (hv : Calibrated v) (hm : ModelSmooth M) (hw : Waves v M L ψ)
    (hc : ∀ᶠ i in R.l, MeanWindow.Center M L (R.h i) (n₁ i) (m₁ i))
    (ht : Tendsto τ₁ R.l (𝓝 0)) (hc' : 0 < c) :
    ∀ᶠ i in R.l, NearEnergy v M L c (timeH (R.h i) (τ₁ i)) (n₁ i) (m₁ i) := by
  have ht' : Tendsto (fun i => -τ₁ i) (Isolate.move ht).l (𝓝 0) := by simpa using! ht.neg
  have he := energy_zero hw (hc.mono fun _ h => h.1)
    (Isolate.flat_zero (central hv hm hw hc false))
  have h := near_path (R := Isolate.move ht) (v := v) (M := M) (n₁ := n₁) (m₁ := m₁)
    ht' (by simp_rw [reverse ht]; exact he) 1 hc' one_pos
  filter_upwards [h,hc] with i hi hh
  exact ⟨hh.1,.inl (hi _ left_mem_uIcc).1⟩

lemma smaller (ht : Tendsto τ₁ R.l (𝓝 0)) (b K : ℝ) :
    ∀ᶠ i in R.l, b * (timeH (R.h i) (τ₁ i)) ^ (K+1) ≤ R.h i ^ K := by
  have he := ((ht.rexp.rpow_const (p := K+1)
    (Or.inl (Real.exp_pos _).ne')).const_mul b).mul R.zero
  rw [mul_zero] at he
  filter_upwards [R.pos,he.eventually (Iic_mem_nhds zero_lt_one)] with i hp hi
  rw [timeH,Real.mul_rpow hp.le (Real.exp_pos _).le,Real.rpow_add_one hp.ne']
  have hh := mul_le_of_le_one_left (Real.rpow_nonneg hp.le K) (show
    b * Real.exp (τ₁ i) ^ (K+1:ℝ) * R.h i ≤ 1 from hi)
  exact le_trans (le_of_eq (by ring)) hh



lemma split_pos (hv : Calibrated v) (hm : ModelSmooth M) (hw : Waves v M L ψ)
    (hc : ∀ᶠ i in R.l, MeanWindow.Center M L (R.h i) (n₁ i) (m₁ i))
    (ht : Tendsto τ₁ R.l (𝓝 0)) (K : ℝ) (hK : 0 ≤ K) :
    ∀ᶠ i in R.l, 0 ≤ τ₁ i →
      |L (timeH (R.h i) (τ₁ i)) (n₁ i) (m₁ i) true -
        L (timeH (R.h i) (τ₁ i)) (n₁ i) (m₁ i) false| ≤ R.h i ^ K := by
  obtain ⟨c,hc',_,_,_,_,_,_,_,_,hg,_⟩ := hw.2.2
  obtain ⟨b,_,hb⟩ := hg (K+1) (by positivity)
  filter_upwards [hc,near hv hm hw hc ht hc',(Isolate.move ht).down.eventually hb,
    smaller ht b K,R.pos] with i hi hn hj he hp ht'
  have hm' : R.h i ≤ timeH (R.h i) (τ₁ i) :=
    le_mul_of_one_le_right hp.le (Real.one_le_exp_iff.mpr ht')
  have hh : High (timeH (R.h i) (τ₁ i)) (n₁ i) :=
    le_trans (Real.rpow_le_rpow_of_nonpos hp hm' (by norm_num : (-1/3:ℝ) ≤ 0)) hi.2.1
  exact (hj _ _ hn hh).trans he


end Corner.LevelDrift
