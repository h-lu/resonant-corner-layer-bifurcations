module
public import Resonant.Concentration.Positive
@[expose] public noncomputable section
namespace Corner.Passage
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Crossing
variable {N : ℕ} {d : Data N} {D : Set (E N)} {v : Normal} {U : Family N}
  {x y : E N} {ψ f : Field N} {χ : Line} {a b c r s t h C ε : ℝ}
  {H l : ℕ → ℝ} {Ψ : ℕ → Field N} {L γ : ℝ}

def Branches (d : Data N) (U : Family N) (c C : ℝ) :=
  ∃ ε > 0, ∃ b : ℕ → Line, ∀ i, 0 < i →
    LocallyLipschitzOn (Ioo 0 ε) (b i) ∧
    (∀ h ∈ Ioo 0 ε, Ordered d h (U h) i (b i h)) ∧
    ∀ᵐ h ∂volume.restrict (Ioo 0 ε), |b i h| ≤ c →
      DifferentiableAt ℝ (b i) h ∧ c ≤ h*deriv (b i) h ∧ h*deriv (b i) h ≤ C

def Loss (d : Data N) (U : Family N) (c C : ℝ) :=
  ∀ᶠ H in 𝓝[>] (0 : ℝ), ∀ τ ∈ Ioo 0 c,
    volume.real (lossSet d U H τ) ≤ C * H ^ (1 - ((N-1 : ℕ) : ℝ)) * τ

lemma branches (hv : Calibrated v) (hd : Geometry d) (hl : Label d D)
    (hu : Reference v d D U) :
    ∃ b > 0, ∃ A > 0, ∀ c ≤ b, ∀ C ≥ A, Branches d U c C := by
  let B : Folds.Base N := ⟨d,hd⟩
  obtain ⟨r,hr,ht⟩ := interval B hu.1
  obtain ⟨a,ha,he⟩ := Concentration.positive hd hv hl hu
  obtain ⟨A,hA,hf⟩ := Virial.speed_upper hd hu
  obtain ⟨s,hs,h⟩ := (nhdsGT_basis 0).mem_iff.mp (he.and hf)
  have hi : Interval B U (min r s) :=
    fun t ht' => ht t ⟨ht'.1,ht'.2.trans_le (min_le_left ..)⟩
  refine ⟨min a 1,lt_min ha zero_lt_one,A,hA,fun c hc C hC =>
    ⟨_,lt_min hr hs,fun i => level B U (i-1),?_⟩⟩
  rintro (_|i) hn
  · contradiction
  refine ⟨hi.locally i,fun _ hh => (hi _ hh).ordered i,?_⟩
  filter_upwards [hi.speeds i,ae_restrict_mem measurableSet_Ioo] with t he' ht' hb
  obtain ⟨hdiff,φ,hφ,hdφ⟩ := he'
  obtain ⟨h₁,h₂⟩ := h (show t ∈ Ioo 0 s from ⟨ht'.1,ht'.2.trans_le (min_le_right ..)⟩)
  refine ⟨hdiff,?_⟩
  change c ≤ t * deriv (level B U i) t ∧ t * deriv (level B U i) t ≤ C
  rw [hdφ]
  have hk := hc.trans (min_le_left ..)
  exact ⟨hk.trans (h₁ _ (hb.trans hk) φ hφ),
    (h₂ _ (hb.trans (hc.trans (min_le_right ..))) φ hφ).trans hC⟩

lemma bounds (hv : Calibrated v) (hd : Geometry d) (hl : Label d D)
    (hu : Reference v d D U) :
    ∃ b > 0, ∃ A > 0, ∀ c ≤ b, ∀ C ≥ A, Branches d U c C ∧ Loss d U c C := by
  obtain ⟨b,hb,A,hA,hq⟩ := branches hv hd hl hu
  obtain ⟨r,hr,B,hB,hs⟩ := Concentration.windows hd hv hl hu
  refine ⟨min b r,lt_min hb hr,max A B,lt_max_of_lt_left hA,fun c hc C hC =>
    ⟨hq _ (hc.trans (min_le_left ..)) _ ((le_max_left ..).trans hC),?_⟩⟩
  filter_upwards [hs,self_mem_nhdsWithin] with H hh hH τ hτ
  refine (hh _ ⟨hτ.1,hτ.2.trans_le (hc.trans (min_le_right ..))⟩).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ((le_max_right ..).trans hC)
    (Real.rpow_nonneg (le_of_lt (show 0 < H from hH)) _)) hτ.1.le


end Corner.Passage
