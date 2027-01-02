module
public import Resonant.ModeCut.Free

@[expose] public noncomputable section
namespace Corner.ModeCut
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Rungs (symbol weight_nn weight_sum mass_sum)
open Rayleigh (energy)
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b c r s h C t D A B ε γ δ η ρ : ℝ} {i j n m k l : ℕ} {σ τ : Bool}
  {u w y x : graph S.A} {p q : Meridian.Index} {I K I₁ I₂ : Set Meridian.Index}
  {f g e : Wave} {α β : ℂ} {z : ℤ} {T : Op S}

lemma weight_add (hu : u ∈ band S I) (hw : w ∈ band S K) (hd : Disjoint I K)
    (M : Cylinder) (h : ℝ) :
    Rungs.weight M h (u+w) = Rungs.weight M h u + Rungs.weight M h w := by
  apply (weight_sum M h (u+w)).unique
  simpa only [amount_add hu hw hd,mul_add] using (weight_sum M h u).add (weight_sum M h w)

lemma normE_add (hu : u ∈ band S I) (hw : w ∈ band S K) (hd : Disjoint I K)
    (M : Cylinder) (h : ℝ) :
    normE M h (u+w) ≤ normE M h u + normE M h w := by
  apply le_of_sq_le_sq _ (add_nonneg (nn ..) (nn ..))
  rw [normE_sq,weight_add hu hw hd,add_sq,normE_sq,normE_sq]
  linarith only [mul_nonneg (nn M h u) (nn M h w)]

lemma form_keep (hw : w ∈ band S I) (u : graph S.A) (M : Cylinder) (h : ℝ) (m : ℕ) :
    ⟪w,free S M h m (keep I u)⟫_ℂ = ⟪w,free S M h m u⟫_ℂ := by
  have he := cross hw (mem Iᶜ u) disjoint_compl_right M h m
  calc
    _ = ⟪w,free S M h m (keep I u + keep Iᶜ u)⟫_ℂ := by
      rw [map_add,inner_add_right,he,add_zero]
    _ = _ := by rw [keep_compl]

lemma apply_keep (hw : w ∈ band S I) (u : graph S.A) :
    ⟪J S.A w,J S.A (keep I u)⟫_ℂ = ⟪J S.A w,J S.A u⟫_ℂ := by
  have he := orthogonal hw (mem Iᶜ u) disjoint_compl_right
  calc
    _ = ⟪J S.A w,J S.A (keep I u + keep Iᶜ u)⟫_ℂ := by
      rw [map_add,inner_add_right,he,add_zero]
    _ = _ := by rw [keep_compl]

lemma split_keep (hu : u ∈ band S I) (K : Set Meridian.Index) :
    keep (I ∩ K) u + keep (I \ K) u = u := by
  apply ext
  intro q
  by_cases hi : q ∈ I
  · by_cases hk : q ∈ K <;> simp [coeff_add,filter_coeff,hi,hk]
  simp [coeff_add,filter_coeff,hi,off hu hi]

lemma partition (I K : Set Meridian.Index) (u : graph S.A) :
    keep (I ∩ K) u + keep (I \ K) u = keep I u := by
  apply ext
  intro q
  by_cases hi : q ∈ I <;> by_cases hk : q ∈ K <;> simp [coeff_add,filter_coeff,hi,hk]

lemma upper_estimate (hu : u ∈ band S I) (m : ℕ)
    (he : ∀ q ∈ I, symbol S M h q + S.d ≤ C * value S M h m q) :
    Rungs.weight M h u ≤ C * energy (free S M h m) u := by
  apply hasSum_le _ (weight_sum ..) ((sum M h m u).mul_left C)
  intro q
  by_cases hq : q ∈ I
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (he q hq) (amount_nonneg ..)
  have hn : amount S u q = 0 := by
    rw [amount,show ⟪_,_⟫_ℂ = 0 from off hu hq]
    simp
  simp [hn]

end Corner.ModeCut
