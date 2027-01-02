module
public import Resonant.ShapeGraph.Uniform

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


lemma ref_uniform (hA : 0 < A) (ha : 0 < a) (hε : 0 < ε) :
    ∃ j : ℕ, ∀ n m, j ≤ n+m → ∀ x ∈ Icc a b, reference A x n m ∈ Ioo 0 ε := by
  obtain ⟨j,hj⟩ := freq_large ha (Real.sqrt A/ε)
  refine ⟨j,fun n m hn x hx => ?_⟩
  have hg : normFreq a n m ≤ normFreq x n m := by
    unfold normFreq
    have := hx.1
    gcongr
  have h := (hj n m hn).trans_le hg
  have hp : 0 < normFreq x n m := lt_trans (by positivity) h
  exact ⟨div_pos (Real.sqrt_pos.2 hA) hp,(div_lt_iff₀ hp).mpr ((div_lt_iff₀' hε).mp h)⟩

def Bracketed (K : Set ℝ) (A ε η : ℝ) (n m : ℕ) (F : ℝ → Line) :=
  ∀ x ∈ K, let u := reference A x n m
    0 < u ∧ Passage (F x) ((1-η)*u) ((1+η)*u) ε

lemma Bracketed.mid (hf : Bracketed K A ε η n m F) (hg : Bracketed K A ε η n m G) :
    Bracketed K A ε η n m (fun x h => (F x h+G x h)/2) :=
  fun x hx => ⟨(hf x hx).1,(hf x hx).2.mid (hg x hx).2⟩

lemma Uniform.brackets (R : Uniform v (Icc a b) Y U r C ε) (ha : 0 < a) (hδ : 0 < δ) :
    ∃ η ∈ Ioo (0:ℝ) 1, η ≤ δ ∧ 3*η*v.a < r/2 ∧
      ∃ j : ℕ, ∀ n m, j ≤ n+m → ∀ σ, Bracketed (Icc a b) v.a ε η n m (copy U n m σ) := by
  have hA := R.size.amplitude
  obtain ⟨η,hη,he,hr⟩ := distance_small hA R.size.radius hδ
  have := hη.1
  have := R.size.endpt
  have := R.size.cost
  obtain ⟨j,hj⟩ := ref_uniform (b := b) hA ha (show 0 < min ε (η*v.a/C)/2 by positivity)
  refine ⟨η,hη,he,hr,j,fun n m hn σ x hx => ⟨(hj n m hn x hx).1,?_⟩⟩
  have ht := (R.control x hx).around (n := n) (m := m) hA (.inl (R.tor x hx)) hη hr
    (by rw [R.shape x hx]; exact hj n m hn x hx) σ
  rwa [R.shape x hx] at ht


end Corner.ShapeGraph
