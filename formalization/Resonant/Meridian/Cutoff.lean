module
public import Resonant.Meridian.Parseval

@[expose] public noncomputable section
namespace Corner.Meridian
open Set Filter Topology MeasureTheory
open scoped ContDiff Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {f g w u : Wave} {U V W : WaveJet} {M : Cylinder} {v : Normal}
  {a b c h z x t ε : ℝ} {s : ℂ} {i j k m n : ℕ} {p q : ℝ × ℝ}

variable {y y' w₀ : H}
variable {F G : Line} {d e : ℝ → ℂ} {l r : ℤ}
variable {L : Ladder}
variable {S : Scale} {A : Weight}
variable {u₀ u₁ : graph A} {v₀ v₁ : graph S.A}


lemma level_finite (S : Scale) (a : ℝ) : {q | level S q < a}.Finite := by
  obtain ⟨i,hi⟩ := eventually_atTop.mp (S.L.high.eventually (eventually_ge_atTop (a-S.d)))
  obtain ⟨N,hN⟩ := exists_nat_gt (a-S.L.lam 0-S.d+1)
  refine ((finite_Iic i).prod (finite_Icc (-(N:ℤ)) N)).subset ?_
  rintro ⟨j,l⟩ h
  change S.L.lam j + (l:ℝ)^2 + S.d < a at h
  have hl : |(l:ℝ)| ≤ (N:ℝ) := by
    nlinarith [sq_abs (l:ℝ),S.L.ordered (Nat.zero_le j),sq_nonneg (|(l:ℝ)|-1)]
  constructor
  · exact le_of_not_gt fun he => by linarith [hi j he.le,sq_nonneg (l:ℝ)]
  · change -(N:ℤ) ≤ l ∧ l ≤ N
    exact_mod_cast abs_le.mp hl

def low (S : Scale) (a : ℝ) := Submodule.span ℂ (mode S '' {q | level S q < a})

instance low_finite (S : Scale) (a : ℝ) : FiniteDimensional ℂ (low S a) :=
  FiniteDimensional.span_of_finite _ ((level_finite S a).image (mode S))

lemma high_bound (hu : v₀ ∈ (low S a)ᗮ) : a * ‖J S.A v₀‖^2 ≤ ‖v₀‖^2 := by
  refine hasSum_le ?_ ((parseval S.L (J S.A v₀)).mul_left a) (energy_sum S v₀)
  intro q
  by_cases hq : level S q < a
  · have h := (Submodule.mem_orthogonal _ _).mp hu (mode S q)
      (Submodule.subset_span (mem_image_of_mem _ hq))
    rw [diagonal] at h
    have hz := (mul_eq_zero.mp h).resolve_left
      (Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le (level_ge S q)).ne')
    simp [hz]
  · exact mul_le_mul_of_nonneg_right (le_of_not_gt hq) (div_nonneg (sq_nonneg _) positive.le)

def truncation (S : Scale) (a : ℝ) : graph S.A →L[ℂ] H :=
  (J S.A).comp (low S a).starProjection

lemma finite_compact (S : Scale) (a : ℝ) : IsCompactOperator (truncation S a) := by
  let K := low S a
  have : ProperSpace K := FiniteDimensional.proper ℂ K
  exact (isCompactOperator_of_locallyCompactSpace_dom K.orthogonalProjectionOnto).clm_comp
    ((J S.A).comp K.subtypeL)

lemma trunc_error (S : Scale) (a : ℝ) (u : graph S.A) :
    a * ‖(J S.A - truncation S a) u‖^2 ≤ ‖u‖^2 := by
  change a * ‖J S.A u - J S.A ((low S a).starProjection u)‖^2 ≤ _
  rw [← map_sub]
  have hh := high_bound (S := S) (a := a) (Submodule.sub_starProjection_mem_orthogonal u)
  refine hh.trans ?_
  have he := Submodule.norm_sq_eq_add_norm_sq_starProjection u (low S a)
  rw [Submodule.starProjection_orthogonal_val] at he
  linarith only [he,sq_nonneg ‖(low S a).starProjection u‖]


end Corner.Meridian
