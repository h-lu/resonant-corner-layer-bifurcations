module
public import Resonant.MeanSpec.Matching

@[expose] public noncomputable section
namespace Corner.MeanSpec
open Set Filter Topology Metric MeasureTheory TopologicalSpace Physical Outside
open Nonlinear Folds Reduce Away Locality MeanZoom
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 440000
variable {N : ℕ} {d : Data N} {B : Base N} {x y z : E N}
  {D Ω T : Set (E N)} {S : Set (Field N)} {U V : Family N}
  {v : Normal} {u w f g φ ψ p q : Field N} {i j k n : ℕ} {a b c h r s t L K : ℝ}
  {ι : Type} {R : Regime ι} {α β : ι → ℝ} {Y W F G P Q : ι → Field N}
  {Λ : Refs N} {A : Corner.Jets N} {δ : Line} {I : ι → ℕ}
variable (H : Bridge R v B S D Λ a δ P Q F G) (M : Wave R v B S D Λ a δ P F α Y)
include H M

def residue (R : Regime ι) (B : Base N) (Q G : ι → Field N) (α : ι → ℝ) (Y : ι → Field N) :=
  fun i => defect B.d (adjustedField B Q G i) (R.h i) (α i) (Y i)

lemma Bridge.defect_flat : FlatOnSet R (fun _ => B.d.closed) (residue R B Q G α Y) := by
  intro K
  filter_upwards [on_iff.mp (H.z_match M (Subset.rfl : B.d.closed ⊆ B.d.closed) K),
    R.pos,M.event,H.left.regular] with i hi hp hm hr x hx
  have he := mode_eq (U := adjustedField B P F i) B.ok hp hr.1 hm.2 hx
  have hu : |(potF R B P F i x - potF R B Q G i x)*Y i x| ≤ R.h i^K := hi _ hx
  have hdef : residue R B Q G α Y i x =
      -((potF R B P F i x - potF R B Q G i x)*Y i x) := by
    rw [residue,defect_eq _ _ hp,he]
    unfold potF
    ring
  rwa [hdef,abs_neg]

lemma Bridge.residual : Cost R true (fun i => sample B (residue R B Q G α Y i)) := by
  refine cost_of_flat ?_ (H.defect_flat M)
  filter_upwards [H.right.regular,M.event] with i hr hm
  exact read_sample B (defect_cont B (F := adjustedField B Q G i) (h := R.h i) hr.1 hm.2.1 _)

lemma Bridge.quasi (K : ℝ) :
    ∀ᶠ i in R.l, Quasi B (R.h i) (adjustedField B Q G i) (α i) (Y i) (R.h i^K) := by
  filter_upwards [H.right.regular,M.event,R.pos,(H.residual M).clm (emb B) K]
    with i hr hm hp he
  refine ⟨hr.1,hm.2.1,?_,he⟩
  rw [← pair_self,sample_unit B hm.2,sub_self,abs_zero]
  positivity

omit M in
lemma Bridge.transport (K : ℝ) :
    ∀ᶠ i in R.l, ∀ b ≤ a, ∀ u, Mode B.d (R.h i) (field B P F i) b u →
      Quasi B (R.h i) (adjustedField B Q G i) b u (R.h i^K) := by
  let A := fun i => {p : ℝ × Field N | p.1 ≤ a ∧ Mode B.d (R.h i) (field B P F i) p.1 p.2}
  have M : Wave (RankOne.across R A) v B S D Λ a δ (P ∘ Prod.fst) (F ∘ Prod.fst)
      (fun p => p.2.1) (fun p => p.2.2) :=
    ⟨H.left.across A,RankOne.over_iff.mpr (Eventually.of_forall fun _ _ h => h)⟩
  filter_upwards [RankOne.over_iff.mp ((H.across A).quasi M K)] with i hi k hk ψ hψ
  exact hi (k,ψ) ⟨hk,hψ⟩


end Corner.MeanSpec
