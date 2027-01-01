module
public import Resonant.ModeSign.Reduce

@[expose] public noncomputable section
namespace Corner.PoleGap
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Crossing Centers
open InverseSquare (Roots Expanding inverse)
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g : Line} {a b x y h c r s t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
  {K : Set ℝ} {U : ℝ → Levels} {σ τ : Bool} {l k d q : ℕ}
  {H : InverseSquare.Family} {S : Meridian.Scale}

def weight (q m : ℕ) : ℝ := (q:ℝ)/(↑(m+1):ℝ)^2

lemma weight_nn (q m : ℕ) : 0 ≤ weight q m := by unfold weight; positivity

abbrev Box (q m : ℕ) := Fin (q*(m+1)) × Fin (q*(m+1))

lemma union {E : Box q m → Set ℝ}
    (hs : ∀ z, volume (E z) ≤ ENNReal.ofReal (4*(weight q m)^2)) :
    volume (⋃ z, E z) ≤ ENNReal.ofReal (InverseSquare.cost (q^4) m) := by
  refine (measure_iUnion_fintype_le volume E).trans
    ((Finset.sum_le_sum (fun z _ => hs z)).trans ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
    nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply le_of_eq
  congr 1
  unfold weight InverseSquare.cost
  push_cast
  field_simp

def Fast (K : Set ℝ) (w : ℝ) (f g : Line) :=
  Expanding K (fun x => w*(f x - g x)) ∨ Expanding K (fun x => w*(g x - f x))

def tube (K : Set ℝ) (w : ℝ) (f g : Line) :=
  {x ∈ K | Fast K w f g ∧ |f x - g x| ≤ w}

lemma tube_bound (K : Set ℝ) (hc : 0 ≤ c) (f g : Line) :
    volume (tube K c f g) ≤ ENNReal.ofReal (4*c^2) := by
  by_cases ht : Fast K c f g
  · rcases ht with ht|ht
    · refine (measure_mono ?_).trans (ht.volume_le (sq_nonneg c))
      intro x hx
      refine ⟨hx.1,?_⟩
      rw [abs_mul,abs_of_nonneg hc,sq]
      exact mul_le_mul_of_nonneg_left hx.2.2 hc
    refine (measure_mono ?_).trans (ht.volume_le (sq_nonneg c))
    intro x hx
    refine ⟨hx.1,?_⟩
    rw [abs_mul,abs_of_nonneg hc,sq,abs_sub_comm]
    exact mul_le_mul_of_nonneg_left hx.2.2 hc
  have he : tube K c f g = ∅ := eq_empty_of_forall_notMem fun _ hx => ht hx.2.1
  simp [he]

def degree (τ : Bool) (m : ℕ) := if τ then 2*m else 0

def Sparse (H : InverseSquare.Family) (K : Set ℝ) (x : ℝ) :=
  ∀ q, ∀ᶠ m in atTop, ∀ τ σ n i, n < q*(m+1) → i < q*(m+1) →
    let f := inverse (H n m false)
    let g := inverse (H i (degree τ m) σ)
    Fast K (weight q m) f g → weight q m < |f x - g x|

lemma sparse (H : InverseSquare.Family) (K : Set ℝ) :
    ∀ᵐ x ∂volume, x ∈ K → Sparse H K x := by
  have he : ∀ᵐ x ∂volume, ∀ q τ σ, ∀ᶠ m in atTop,
      x ∉ ⋃ z : Box q m, tube K (weight q m) (inverse (H z.1 m false))
        (inverse (H z.2 (degree τ m) σ)) := by
    refine ae_all_iff.mpr fun q => ae_all_iff.mpr fun τ => ae_all_iff.mpr fun σ =>
      InverseSquare.avoid (q := q^4) fun m => union ?_
    exact fun z => tube_bound K (weight_nn ..) _ _
  filter_upwards [he] with x hx hk q
  refine Filter.eventually_all.mpr fun τ => Filter.eventually_all.mpr fun σ => ?_
  filter_upwards [hx q τ σ] with m hm n i hn hi
  intro f g ht
  exact lt_of_not_ge fun h => hm (mem_iUnion.mpr ⟨(⟨n,hn⟩,⟨i,hi⟩),hk,ht,h⟩)

end Corner.PoleGap
