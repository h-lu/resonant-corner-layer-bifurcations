module
public import Resonant.GraphBounds.Cells

@[expose] public noncomputable section
namespace Corner.GraphBounds
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {F G : Line} {a b C h z x t k : ℝ} {i j n m l : ℕ} {α β : ℂ}
  {f g u w : Wave} {p q : Plane} {I J : Axis}
open Words
variable {d e : Letter} {s r : List Letter} {P Q : Strip.Field}
variable {y y' : H} {c : ℝ} {T U : Words.Pairing}
open Away
variable {ι : Type} {R : Regime ι} {A D : ι → Words.Pairing}
  {B K : ι → ℝ} {Y W : ι → Wave} {χ : ι → ℂ} {E : ι → Strip.Field}


def wall (S : Scale) (n : ℕ) : Strip.Field := fun p => iteratedDeriv n S.L.potential p.1

lemma dz_wall (S : Scale) (n : ℕ) (d : Letter) :
    slope d (wall S n) = if d = .vertical then wall S (n+1) else 0 := by
  funext p
  have ht : DifferentiableAt ℝ (iteratedDeriv n S.L.potential) p.1 :=
    ContDiff.differentiable_iteratedDeriv' n (S.L.valid.smooth.of_le (by simp)) p.1
  have he := ht.hasDerivAt.comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
  change fderiv ℝ ((iteratedDeriv n S.L.potential) ∘ Prod.fst) p (dir d) = _
  rw [he.fderiv]
  cases d <;> simp [Words.dir,GraphBounds.wall,iteratedDeriv_succ]

lemma wall_bound (S : Scale) (s : List Letter) (n : ℕ) :
    ∃ C ≥ 0, ∀ p, |shift s (wall S (n+1)) p| ≤ C := by
  induction s generalizing n with
  | nil =>
    obtain ⟨C,hC,hb⟩ := Orbit.potential_bound S.L.valid n
    exact ⟨C,hC.le,fun p => hb p.1⟩
  | cons d s ih =>
    rw [shift,dz_wall]
    split
    · exact ih _
    · exact ⟨0,le_rfl,fun p => by simp [shift_zero]⟩

lemma wall_deriv (R : Regime ι) (S : Scale) (d : Letter) :
    Symbol R (fun _ => slope d (wall S 0)) := by
  refine ⟨Eventually.of_forall (fun _ => (Words.confining S).slope' d),fun s => ?_⟩
  rw [dz_wall]
  split
  · obtain ⟨C,hC,he⟩ := wall_bound S s 0
    exact ⟨_,Variation.Growth.const hC,Eventually.of_forall fun _ => he⟩
  exact ⟨_,Variation.Growth.const (a := 0) le_rfl,Eventually.of_forall fun i p => by simp [shift_zero]⟩

lemma wall_regular (R : Regime ι) (S : Scale) (d : Letter) :
    Regular R S (fun _ => comm d (cell (wall S 0) 0 0)) := by
  apply (((wall_deriv R S d).regular S 0 0).mul (Cost.const R (-1 : ℂ))).congr
  refine Eventually.of_forall fun _ g f hg hf => ?_
  simp only [neg_one_mul]
  exact comm_pure (Words.confining S) d hg hf


end Corner.GraphBounds
