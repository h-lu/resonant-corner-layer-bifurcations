module
public import Resonant.LevelDrift.Energy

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

lemma near_path (ht : Tendsto τ₁ R.l (𝓝 0))
    (he : Tendsto (fun i => energy v M (n₁ i) (m₁ i) (timeH (R.h i) (τ₁ i))) R.l (𝓝 0))
    (C : ℝ) (hc : 0 < c) (hδ : 0 < δ) :
    ∀ᶠ i in R.l, ∀ x ∈ segment R τ₁ i, |waveCompare v M x (n₁ i) (m₁ i)| ≤ c ∧
      C * (if M.toroidal then x^2 else x) + 2*|energy v M (n₁ i) (m₁ i) x| ≤ δ := by
  have hx := coordinate ht
  have hy := along ht he
  have hz : Tendsto (fun z => if M.toroidal then z.2^2 else z.2) (path R τ₁).l (𝓝 0) := by
    split_ifs
    · simpa using hx.pow 2
    exact hx
  have h₁ := (hy.add (hx.mul_const (avg (betaZero v M)))).abs
  have h₂ := (hz.const_mul C).add (hy.abs.const_mul 2)
  simp only [zero_mul,add_zero,abs_zero,mul_zero] at h₁ h₂
  exact RankOne.over_iff.mp (show ∀ᶠ z in (path R τ₁).l,
    |waveCompare v M z.2 (n₁ z.1) (m₁ z.1)| ≤ c ∧ C * (if M.toroidal then z.2^2 else z.2) +
      2*|energy v M (n₁ z.1) (m₁ z.1) z.2| ≤ δ from by
    filter_upwards [h₁.eventually (Iic_mem_nhds hc),h₂.eventually (Iic_mem_nhds hδ)]
      with z h₁' h₂'
    rw [comparison]
    exact ⟨h₁',h₂'⟩)

lemma velocity (hs : WaveSpeed M L x C n m σ) (v : Normal) :
    |x*deriv (fun t => L t n m σ) x - 2*v.a| ≤
      C * (if M.toroidal then x^2 else x) + 2*|energy v M n m x| := by
  obtain ⟨hd,h⟩ := hs
  rw [RefBuild.log_one hd] at h
  rw [energy_eq,abs_le]
  constructor <;> linarith [abs_le.mp h,
    le_abs_self ((meridianK M x n)^2 + (x*m)^2 - v.a),
    neg_le_abs ((meridianK M x n)^2 + (x*m)^2 - v.a)]


theorem speed (hw : Waves v M L ψ) (ht : Tendsto τ₁ R.l (𝓝 0))
    (ha : ∀ᶠ i in R.l, admissible M (m₁ i))
    (hl : Tendsto (fun i => L (timeH (R.h i) (τ₁ i)) (n₁ i) (m₁ i) (σ₁ i)) R.l (𝓝 0))
    (hδ : 0 < δ) :
    ∀ᶠ i in R.l, ∀ s, |L (timeH (R.h i) (τ₁ i)) (n₁ i) (m₁ i) s -
      L (R.h i) (n₁ i) (m₁ i) s - 2*v.a*τ₁ i| ≤ δ*|τ₁ i| := by
  have he := energy_zero (R := Isolate.move ht) hw ha hl
  obtain ⟨c,hc,C,_,ε,hε,_,hL,_,hs,_⟩ := hw.2.2
  filter_upwards [ha,near_path ht he C hc hδ,R.pos,(Isolate.move ht).pos,
    R.zero.eventually (gt_mem_nhds hε),(Isolate.move ht).zero.eventually (gt_mem_nhds hε)]
    with i hm hi hh hu₀ hx hy s
  have hh' : R.h i ∈ Ioo 0 ε := ⟨hh,hx⟩
  have hy' : timeH (R.h i) (τ₁ i) ∈ Ioo 0 ε := ⟨hu₀,hy⟩
  have hu : segment R τ₁ i ⊆ Ioo (0:ℝ) ε := ordConnected_Ioo.uIcc_subset hh' hy'
  have h := difference (hL (n₁ i) (m₁ i) s) hh' hy' (A := 2*v.a) (δ := δ) (by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hu hs,
      ae_restrict_mem measurableSet_uIcc] with x hd hz
    exact (velocity (hd _ _ ⟨hm,.inl (hi x hz).1⟩ s) v).trans (hi x hz).2)
  have heq : Real.log (timeH (R.h i) (τ₁ i)) - Real.log (R.h i) = τ₁ i := by
    rw [timeH,Real.log_mul hh.ne' (Real.exp_pos _).ne',Real.log_exp,add_sub_cancel_left]
  rwa [heq] at h


end Corner.LevelDrift
