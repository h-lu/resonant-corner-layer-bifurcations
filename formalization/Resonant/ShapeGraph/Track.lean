module
public import Resonant.ShapeGraph.Brackets

@[expose] public noncomputable section
namespace Corner.ShapeGraph
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Crossing
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {F G : ℝ → Line} {f g : Line} {a b x y h c r s t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
open Centers
variable {K : Set ℝ} {H : Line} {U : ℝ → Levels} {Y : ℝ → Cylinder}
  {W : ℝ → Traveling} {P : Revolution} {σ τ : Bool} {l k d q : ℕ} {z u w : ℝ}


structure Track (K : Set ℝ) (A r ε δ : ℝ) (n m : ℕ) (F : ℝ → Line) (H : Line) : Prop where
  point : ∀ x ∈ K, H x ∈ Ioo 0 ε ∧ F x (H x) = 0 ∧
    |H x * Real.sqrt ((x*n)^2+(m : ℝ)^2) / Real.sqrt A - 1| ≤ δ ∧
    ∀ h ∈ Ioo 0 ε, F x h = 0 → h = H x
  inside : ∀ x ∈ K, |mainTerm A n m x (H x)| < r
  crosses : ∀ x ∈ K, ∃ u w, Passage (F x) u w ε

lemma close_to_main (ha : 0 < A) (hη : η ∈ Ioo (0:ℝ) 1) (hr : 3*η*A < r/2)
    (hh : |h * normFreq x n m / Real.sqrt A - 1| ≤ η) :
    |mainTerm A n m x h| < r := by
  let e := h * normFreq x n m / Real.sqrt A - 1
  have hu : |e| ≤ η := hh
  have he : mainTerm A n m x h = e*(e+2)*A := by
    have ht : (e+1)^2*A = h^2*((x*n)^2+(m:ℝ)^2) := by
      rw [show e+1 = h * normFreq x n m / Real.sqrt A by unfold e; ring,div_pow,
        Real.sq_sqrt ha.le,div_mul_cancel₀ _ ha.ne',mul_pow,freq_sq]
    unfold mainTerm
    linarith only [ht]
  have hA := hη.1
  rw [he,abs_mul,abs_mul,abs_of_pos ha]
  have ht : |e+2| ≤ 3 := by rw [abs_le]; constructor <;> linarith [abs_le.mp hu,hη.2]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul hu ht (abs_nonneg _) hA.le) ha.le).trans_lt ?_
  linarith [mul_pos hA ha]

lemma Bracketed.track (hf : Bracketed K A ε η n m F) (ha : 0 < A)
    (hη : η ∈ Ioo (0:ℝ) 1) (he : η ≤ δ) (hr : 3*η*A < r/2) :
    ∃ H, Track K A r ε δ n m F H := by
  choose! H hH using fun x hx => (hf x hx).2.unique.exists
  have hi (x : ℝ) (hx : x ∈ K) :
      |H x * normFreq x n m / Real.sqrt A - 1| ≤ η := by
    obtain ⟨hu,hp⟩ := hf x hx
    have hb := hp.relative hu rfl rfl le_rfl (hH x hx).1 (hH x hx).2
    rwa [reference,div_div_eq_mul_div] at hb
  refine ⟨H,fun x hx => ⟨(hH x hx).1,(hH x hx).2,(hi x hx).trans he,
    fun h hh hz => (hf x hx).2.unique.unique ⟨hh,hz⟩ (hH x hx)⟩,
    fun x hx => close_to_main ha hη hr (hi x hx),fun x hx => ⟨_,_,(hf x hx).2⟩⟩


end Corner.ShapeGraph
