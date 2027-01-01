module
public import Resonant.ModeCut.Basis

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

def normE (M : Cylinder) (h : ℝ) (u : graph S.A) := Real.sqrt (Rungs.weight M h u)

lemma nn (M : Cylinder) (h : ℝ) (u : graph S.A) : 0 ≤ normE M h u := Real.sqrt_nonneg _

lemma normE_sq (M : Cylinder) (h : ℝ) (u : graph S.A) : normE M h u ^ 2 = Rungs.weight M h u :=
  Real.sq_sqrt (weight_nn ..)

lemma normE_cont (M : Cylinder) (h : ℝ) : Continuous (normE (S := S) M h) :=
  (GroundSlice.weight_cont S M h).sqrt

lemma mass_le (M : Cylinder) (h : ℝ) (u : graph S.A) : ‖J S.A u‖ ≤ normE M h u :=
  (Real.le_sqrt (norm_nonneg _) (weight_nn ..)).mpr (GroundBand.mass_weight ..)

lemma coeff_add (u w : graph S.A) (q : Meridian.Index) :
    coeff (u+w) q = coeff u q + coeff w q := by rw [coeff,map_add,inner_add_right]; rfl

lemma coeff_sub (u w : graph S.A) (q : Meridian.Index) :
    coeff (u-w) q = coeff u q - coeff w q := by rw [coeff,map_sub,inner_sub_right]; rfl

lemma keep_compl (I : Set Meridian.Index) (u : graph S.A) :
    keep I u + keep Iᶜ u = u := by
  apply ext
  intro q
  by_cases hq : q ∈ I <;> simp [coeff_add,filter_coeff,hq]

lemma subtract (hk : K ⊆ I) (u : graph S.A) :
    keep I u - keep K u = keep (I \ K) u := by
  apply ext
  intro q
  by_cases hq : q ∈ K
  · simp [coeff_sub,filter_coeff,hq,hk hq]
  simp [coeff_sub,filter_coeff,hq]

lemma agree (hu : u ∈ band S I) : keep I u = u := by
  apply ext
  intro q
  rw [filter_coeff]
  split
  · rfl
  exact (off hu ‹_›).symm

lemma include_band (hu : u ∈ band S I) (hi : I ⊆ K) : u ∈ band S K :=
  of_off fun _ hp => off hu (mt (@hi _) hp)

lemma intersect (I K : Set Meridian.Index) (u : graph S.A) :
    keep I (keep K u) = keep (I ∩ K) u := by
  apply ext
  intro q
  by_cases hq : q ∈ I <;> simp [filter_coeff,hq]

lemma nested (hi : I ⊆ K) (u : graph S.A) : keep I (keep K u) = keep I u := by
  rw [intersect,inter_eq_self_of_subset_left hi]

lemma amount_of (I : Set Meridian.Index) (u : graph S.A) (q : Meridian.Index) :
    amount S (keep I u) q = if q ∈ I then amount S u q else 0 := by
  change ‖coeff (keep I u) q‖^2 / period = _
  rw [filter_coeff]
  by_cases hq : q ∈ I <;> simp [hq,amount,coeff]

lemma contract (I : Set Meridian.Index) (M : Cylinder) (h : ℝ) (u : graph S.A) :
    normE M h (keep I u) ≤ normE M h u := by
  apply Real.sqrt_le_sqrt
  apply hasSum_le _ (weight_sum ..) (weight_sum ..)
  intro q
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (Rungs.coeff_pos ..))
  rw [amount_of]
  split
  · exact le_rfl
  exact amount_nonneg ..

lemma monotone (hi : I ⊆ K) (M : Cylinder) (h : ℝ) (u : graph S.A) :
    normE M h (keep I u) ≤ normE M h (keep K u) := by
  simpa only [nested hi] using contract I M h (keep K u)

end Corner.ModeCut
