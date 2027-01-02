module
public import Resonant.WindowSum.Grid

@[expose] public noncomputable section
namespace Corner.WindowSum
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {Y : Cylinder} {L : Levels} {ψ : Traveling}
    {N k n m j i M : ℕ} {a b c r s t C A B H p θ ε δ ρ η h x y D : ℝ}
    {d : Data N} {U : Family N} {f : Field N} {σ : Bool}
open Centers MeanWindow SingularPatch
open scoped ENNReal
open WindowGap
variable {ι X : Type} {I : Set ℝ} {V : ι → Set ℝ} {R : ℝ} {z : ℕ → ℕ → ℝ}

variable [MeasureSpace X] (S : Scheme v Y L p) (G : Grid X Y N)

def values (d : Data N) (A : ℝ) (M : ℕ) (θ R : ℝ) :=
  total (S.events d A M θ R) (G.tile R) (factor Y)

def score (d : Data N) (A : ℝ) (M : ℕ) (θ : ℝ) (x : X) :=
  liminf (fun R => values S G d A M θ R x) (𝓝[>] 0)

lemma cost (hR : 0 < R) :
    ∫⁻ x, values S G d A M θ R x ≤ pool d A M θ R :=
  control (S.disjoint _ _ _ _ _) S.subset (G.measurable R) (G.size _ hR)

lemma budget :
    ∫⁻ x, score S G d A M θ x ≤ liminf (pool d A M θ) (𝓝[>] 0) := by
  apply le_trans (lintegral_liminf_le (u := 𝓝[>] (0 : ℝ)) (f := values S G d A M θ)
    (fun R => measurable _ (G.measurable R)))
  exact liminf_le_liminf (show ∀ᶠ R in 𝓝[>] (0:ℝ), _ from
    eventually_mem_nhdsWithin.mono fun _ h => cost S G h)

lemma afford {x : X} {w : ℕ} (u : ℝ → Key)
    (ht : ∀ᶠ R in 𝓝[>] (0:ℝ), x ∈ G.tile R (u R))
    (hu : ∀ᶠ R in 𝓝[>] (0:ℝ), S.openAt (u R))
    (hr : ∀ᶠ R in 𝓝[>] (0:ℝ), region (S.z (u R).1 (u R).2) p ⊆ Icc R (2*R))
    (hl : ∀ᶠ R in 𝓝[>] (0:ℝ), (w:ℕ∞) ≤ (localSet d A M θ (S.z (u R).1 (u R).2) p).encard) :
    (w:ℝ≥0∞) * factor Y ≤ score S G d A M θ x := by
  refine le_liminf_of_le (h := ?_)
  filter_upwards [ht,hu,hr,hl] with R ht hu hr hl
  have hw := ENat.toENNReal_mono (hl.trans (encard_le_encard (S.include_local hu hr)))
  rw [ENat.toENNReal_coe] at hw
  exact (mul_le_mul_left hw (factor Y)).trans (unit_le (S.events d A M θ R) ht)

end Corner.WindowSum
