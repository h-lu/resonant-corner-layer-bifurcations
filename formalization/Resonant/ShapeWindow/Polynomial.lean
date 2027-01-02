module
public import Resonant.ShapeWindow.Order

@[expose] public noncomputable section
namespace Corner.ShapeWindow
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Outside ShapeAngle TubeChart ShapeDefect ShapeLimit
variable {v : Normal} {P : Revolution} {K : Set ℝ} {S : ℕ → ShapeODE.Profile}
    {d : Data 3} {Λ : Set (E 3)} {U : Family 3} {A : Coeff 3} {g : Placement}
    {a b s t h r ρ x φ z C : ℝ} {i j k l : ℕ} {M : Cylinder}
    {θ : Line} {α : ℕ → ℝ}
open ShapePlace
open JetPull (Slot)
open ShapeTail ShapeSum Away Mixed JetPull
variable {n m : ℕ}
variable {ι : Type} {R : Regime ι} {p : ι → Space} {u : ι → Slot}

def shift (ρ : ℝ) (F : ShapeODE.Profile) (q : ShapeODE.Point) :=
  ShapeODE.joint F (q + (ρ,0,0))

lemma coefficient (hs : Profiles v P S) (hf : TorusFamily P)
    (hr : ρ ∈ P.I) (H : Window R p) (n j : ℕ) :
    Path R p false n (fun _ q => ShapeCut.rad P (S j) (ρ,q.2.2.1) q.2.1) := by
  have hg : ShapeODE.Growing P.I (j+1:ℕ) (ShapeCut.rad P (S j)) :=
    (ShapeCut.growth hf (hs.data j)).mono (by omega)
  let L : Space →L[ℝ] ShapeODE.Point := (0 : Space →L[ℝ] ℝ).prod position
  have eqv : (fun (_ : ι) (q : Space) => ShapeCut.rad P (S j) (ρ,q.2.2.1) q.2.1) =
      fun _ => shift ρ (ShapeCut.rad P (S j)) ∘ L := by
    funext i q
    change _ = ShapeODE.joint _ (((0,q.2.1,q.2.2.1):ShapeODE.Point)+(ρ,0,0))
    simp only [Prod.mk_add_mk,zero_add,add_zero]
    rfl
  rw [eqv]
  apply Run.pre L (f := fun _ => shift ρ (ShapeCut.rad P (S j)))
  have he (i) : L (p i) + (ρ,0,0) = (ρ,(p i).2.1,(p i).2.2.1) := by
    change ((0,(p i).2.1,(p i).2.2.1):ShapeODE.Point) + _ = _
    simp
  apply Run.of_iterated
  · apply Eventually.of_forall
    intro i
    have hh : ContDiffAt ℝ ∞ (ShapeODE.joint (ShapeCut.rad P (S j)))
        (L (p i) + (ρ,0,0)) := by
      rw [he]
      exact hg.reorder hr _ _
    exact hh.comp (f := fun q => q + (ρ,0,0)) (L (p i)) (contDiffAt_id.add contDiffAt_const)
  intro k _
  obtain ⟨C,hC,hb⟩ := hg.estimate hf.1 (singleton_subset_iff.mpr hr) isCompact_singleton k
  apply Cost.of_le (polynomial H (j+1) hC)
  filter_upwards with i
  unfold shift
  rw [iteratedFDeriv_comp_add_right,he]
  exact hb _ (mem_singleton ρ) _ _

lemma initial (hs : Profiles v P S) (hf : TorusFamily P)
    (hr : ρ ∈ P.I) (H : Window R p) (n m : ℕ) :
    Path R p false n (fun i q => ∑ j ∈ Finset.range m,
      (timeH (R.h i) q.1)^(j+1) * ShapeCut.rad P (S (j+1)) (ρ,q.2.2.1) q.2.1) := by
  induction m with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty]
    exact Run.const R p n 0
  | succ m ih =>
    simp only [Finset.sum_range_succ]
    exact ih.add (((H.clock n).pow (m+1)).mul (coefficient hs hf hr H n (m+1)))

end Corner.ShapeWindow
