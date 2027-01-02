module
public import Resonant.Passage.Branches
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

def CompressedEstimate (v : Normal) (d : Data N) (D : Set (E N)) (U : Family N) :=
  ∃ χ, Cut χ d.r₀ ∧ ∃ c > 0, ∃ C > 0,
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ l, |l| ≤ c → ∀ ψ, Mode d h (U h) l ψ →
      let f := compressed v d χ h ψ
      |surfacePair D f f - 1| ≤ C*h^2 ∧
      |speedForm d U h ψ - 2*(∫ y in D, (alpha v d y + l)*(f y)^2 ∂area N)| ≤ C*h

lemma complete (hv : Calibrated v) (hd : Geometry d) (hl : Label d D)
    (hu : Reference v d D U) (he : CompressedEstimate v d D U) : Speed v d D U := by
  obtain ⟨χ,hχ,c,hc,C,hC,h⟩ := he
  obtain ⟨b,hb,A,_,h₁⟩ := bounds hv hd hl hu
  refine ⟨χ,hχ,min b c,lt_min hb hc,max A C,lt_max_of_lt_right hC,?_,
    h₁ _ (min_le_left ..) _ (le_max_left ..)⟩
  filter_upwards [h,self_mem_nhdsWithin] with t ht hp l ht' φ hφ
  obtain ⟨hm,hs⟩ := ht _ (ht'.trans (min_le_right ..)) _ hφ
  exact ⟨hm.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _)),
    hs.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (le_of_lt (show 0 < t from hp)))⟩

lemma necessary (h : Speed v d D U) : CompressedEstimate v d D U := by
  obtain ⟨χ,hχ,c,hc,C,hC,h,_⟩ := h
  exact ⟨χ,hχ,c,hc,C,hC,h⟩


end Corner.Passage
