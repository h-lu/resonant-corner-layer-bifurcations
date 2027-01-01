module
public import Resonant.Folds.Spectra

@[expose] public noncomputable section
namespace Corner.Folds
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti Physical Nonlinear
open scoped ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {N : ℕ}
variable {B : Base N} {x y : E N} {f g : Field N} {u v w : X B} {h a : ℝ}
variable {φ : Field N} {μ : ℝ} {z : X B}
variable {K U : Set (E N)}
variable {p p' : Y B} {r : X B} {b : ℝ}
variable {k : ℝ} {s : Setup B.d (fun _ => f) h 1 1} {t : Setup B.d (fun _ => g) k 1 1}
variable {i : ℕ} {ε : ℝ} {A : Physical.Expansion s} {M : Physical.Expansion t}


lemma neighbours
    (hu : ∀ x : B.d.closed, f x = u x) (hw : ∀ x : B.d.closed, g x = w x)
    (hg : ∀ j, j ≠ i → 3*ε < |A.val j / h^2|)
    (hd : dist (pot (h^3) u) (pot (k^3) w) < ε) (hm : |μ / k^2| < ε)
    (j : ℕ) (hj : j ≠ i) :
    (M.val j < 0 ↔ A.val j < 0) ∧ |μ| < |M.val j| := by
  have hh := abs_lt.mp ((minmax_dist A M hu hw j).trans_lt hd)
  have h₁ := sq_pos_of_pos s.pos
  have h₂ := sq_pos_of_pos t.pos
  have hpos := (abs_nonneg _).trans_lt hm
  have neg {x y : ℝ} (hy : 0 < y) : x / y < 0 ↔ x < 0 := by rw [div_lt_iff₀ hy,zero_mul]
  have ha (x : ℝ) : |x| / k^2 = |x/k^2| := by rw [abs_div,abs_of_pos h₂]
  have hi : |μ/k^2| < |M.val j/k^2| ↔ |μ| < |M.val j| := by
    rw [← ha,← ha,div_lt_div_iff_of_pos_right h₂]
  rw [← neg (x := M.val j) h₂,← neg (x := A.val j) h₁,← hi]
  rcases lt_or_ge (A.val j / h^2) 0 with hn|hn
  · have hl := hg j hj
    rw [abs_of_neg hn] at hl
    have hn' : M.val j / k^2 < 0 := by linarith
    rw [abs_of_neg hn']
    exact ⟨iff_of_true hn' hn,by linarith⟩
  · have hl := hg j hj
    rw [abs_of_nonneg hn] at hl
    have hn' : 0 < M.val j / k^2 := by linarith
    rw [abs_of_pos hn']
    exact ⟨iff_of_false hn'.not_gt hn.not_gt,by linarith⟩

lemma nearest_of_gap
    (hl : Level (B.d.perturb φ) k g μ)
    (hx : ∀ j, j ≠ i → |μ| < |M.val j|) :
    M.val i = μ ∧ Nearest (B.d.perturb φ) k g μ := by
  obtain ⟨j,hj⟩ := occurs M hl
  have he : ∀ j, M.val j = μ → j = i := fun j h => by_contra fun hn =>
    (hx j hn).ne (congrArg abs h.symm)
  have hi : M.val i = μ := he j hj ▸ hj
  refine ⟨hi,hl,?_,fun ν hν hn => ?_⟩
  · have h1 : (M.val ⁻¹' {μ}).ncard = 1 := Set.ncard_eq_one.mpr
      ⟨i,eq_singleton_iff_unique_mem.mpr ⟨hi,fun j => he j⟩⟩
    exact h1 ▸ counts M bddAbove_singleton φ
  · obtain ⟨n,rfl⟩ := occurs M hν
    exact hx n (fun h => hn (h.symm ▸ hi))

lemma inertia_of_gap (hi : A.val i = 0) (he : M.val i = μ)
    (hx : ∀ j, j ≠ i → (M.val j < 0 ↔ A.val j < 0) ∧ |μ| < |M.val j|)
    (φ : Field N) :
    Inertia (B.d.perturb φ) k g ((A.val ⁻¹' Iio 0).ncard + if μ < 0 then 1 else 0)
      (if μ = 0 then 1 else 0) := by
  constructor
  · have hc := counts M bddAbove_Iio φ (S := Iio 0)
    by_cases hn : μ < 0
    · have hm : M.val ⁻¹' Iio 0 = insert i (A.val ⁻¹' Iio 0) := by
        ext j
        by_cases hj : j = i
        · simp [hj,he,hn]
        · simp [hj,(hx j hj).1]
      rw [hm,Set.ncard_insert_of_notMem (by simp [hi]) (A.finite bddAbove_Iio)] at hc
      simpa [hn] using hc
    · have hm : M.val ⁻¹' Iio 0 = A.val ⁻¹' Iio 0 := by
        ext j
        by_cases hj : j = i
        · simp [hj,he,hi,hn]
        · exact (hx j hj).1
      simpa [hn,hm] using hc
  · have h0 : ∀ j, j ≠ i → M.val j ≠ 0 := by
      intro j hj h
      have hh := (hx j hj).2
      rw [h,abs_zero] at hh
      exact (abs_nonneg _).not_gt hh
    have hc := counts M (bddAbove_singleton (a := 0)) φ
    by_cases hn : μ = 0
    · have he' : M.val ⁻¹' {0} = {i} :=
        eq_singleton_iff_unique_mem.mpr ⟨he.trans hn,fun j h => by_contra fun hj => h0 j hj h⟩
      simpa [hn,he'] using hc
    · have he' : M.val ⁻¹' {0} = ∅ := by
        apply eq_empty_of_forall_notMem
        intro j
        by_cases hj : j = i
        · simp [hj,he,hn]
        · exact h0 j hj
      simpa [hn,he'] using hc


end Corner.Folds

