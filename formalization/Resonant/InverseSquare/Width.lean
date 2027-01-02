module
public import Resonant.InverseSquare.Roots

@[expose] public noncomputable section
namespace Corner.InverseSquare
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Crossing
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {F : Bool → Line} {f g : Line} {a b x y h c r s t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
open Centers Azimuth
variable {K : Set ℝ} {U : ℝ → Levels} {σ τ : Bool} {l k d q : ℕ}
variable {H : Family}


lemma threshold (ha : 0 < a) (hA : 0 < A) (hC : 0 < C) :
    ∃ d : ℕ, ∀ n i : ℕ, d ≤ n → i < n → ∀ x, a ≤ x →
      1 + 2*C/x + 2*C/x ≤ 2*x*(n:ℝ)^2/A - 2*x*(i:ℝ)^2/A := by
  obtain ⟨d,hd⟩ := exists_nat_gt ((1+2*C/a+2*C/a)*A/(2*a))
  refine ⟨d,fun n i hn hi x hx => ?_⟩
  have hg := (hd.trans_le (Nat.cast_le.mpr hn)).trans_le (square_gap hi)
  rw [div_lt_iff₀' (by positivity)] at hg
  have h₁ := div_le_div_of_nonneg_left (show 0 ≤ 2*C by positivity) ha hx
  rw [← sub_div,← mul_sub,le_div_iff₀ hA]
  exact (mul_le_mul_of_nonneg_right (add_le_add (add_le_add le_rfl h₁) h₁) hA.le).trans
    (hg.le.trans (mul_le_mul_of_nonneg_right (by gcongr)
      ((Nat.cast_nonneg _).trans (square_gap hi))))

def Expanding (K : Set ℝ) (f : Line) :=
  ∀ x ∈ K, ∀ y ∈ K, x ≤ y → y-x ≤ f y-f x

lemma expanding (hf : LocallyLipschitzOn (Icc a b) f)
    (hs : ∀ᵐ x ∂volume.restrict (Icc a b), 1 ≤ deriv f x) : Expanding (Icc a b) f := by
  intro x hx y hy hxy
  have ht : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
  obtain ⟨D,hd⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    isCompact_Icc (hf.mono ht)
  have hac := LipschitzOnWith.absolutelyContinuousOnInterval (K := D) (f := f) (a := x)
    (b := y) (by rwa [uIcc_of_le hxy])
  simpa using ac_bound hac hxy (ae_restrict_of_ae_restrict_of_subset ht hs)

lemma Roots.expand (R : Roots v (Icc a b) U H j C) (ha : 0 < a) (hA : 0 < v.a) :
    ∃ d : ℕ, ∀ n m i l : ℕ, ∀ σ τ, j ≤ n+m → j ≤ i+l → d ≤ n → i < n →
      Expanding (Icc a b) (inverse (H n m σ) - inverse (H i l τ)) := by
  obtain ⟨d,hd⟩ := threshold ha hA R.pos
  refine ⟨d,fun n m i l σ τ hn hi hd' hn' =>
    expanding ((R.lip _ _ hn σ).sub (R.lip _ _ hi τ)) ?_⟩
  filter_upwards [R.speed _ _ hn σ,R.speed _ _ hi τ,ae_restrict_mem measurableSet_Icc] with x hf hg hx
  rw [(hf.1.hasDerivAt.sub hg.1.hasDerivAt).deriv]
  linarith only [(abs_le.mp hf.2).1,(abs_le.mp hg.2).2,hd n i hd' hn' x hx.1]

lemma Expanding.volume_le (hf : Expanding K f) (hr : 0 ≤ r) :
    volume {x ∈ K | |f x| ≤ r} ≤ ENNReal.ofReal (4*r) := by
  rcases ({x ∈ K | |f x| ≤ r} : Set ℝ).eq_empty_or_nonempty with he|⟨a,ha⟩
  · simp [he]
  have ht : {x ∈ K | |f x| ≤ r} ⊆ Icc (a-2*r) (a+2*r) := by
    intro b hb
    rcases le_total a b with h|h
    · exact ⟨by linarith,by linarith [hf a ha.1 b hb.1 h,(abs_le.mp ha.2).1,(abs_le.mp hb.2).2]⟩
    exact ⟨by linarith [hf b hb.1 a ha.1 h,(abs_le.mp ha.2).2,(abs_le.mp hb.2).1],by linarith⟩
  refine (measure_mono ht).trans ?_
  rw [Real.volume_Icc,show a+2*r-(a-2*r) = 4*r by ring]


end Corner.InverseSquare
