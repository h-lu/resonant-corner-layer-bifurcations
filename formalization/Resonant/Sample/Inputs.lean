module
public import Resonant.Sample.Paths

@[expose] public noncomputable section
namespace Corner.Sample
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Outside RefBuild Mobile Shore
variable {N : ℕ} {d e : Data N} {x y : E N} {s t r : ℝ} {i j k m : ℕ}
    {p q g : Field N} {ι κ X Y Z : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]


variable {P : Pool N} (b : ι → Spot P)
  {z : ℝ × E N} {c : Path N}

lemma unvaried {F : Slow N X}
    (he : ∀ (c : Path N) t, F (c.run t) = F c.base)
    (h : Tame (fun i => (b i).x) (fun i => F (b i).c.base)) : Seen b F := by
  refine (h.comp (F := fun _ => Prod.snd) (a := Spot.point ∘ b) ((spots_space P).reindex b)).congr fun i => .of_forall fun z => ?_
  exact congrFun (he _ _) _

def meanField : Slow N ℝ := fun a => a.d.p
def gapField : Slow N ℝ := fun a => a.d.q
def signed : Slow N ℝ := fun a => a.tube.ρ
def scale : Slow N ℝ := fun a => cubeScale a.tube
def projectFoot : Slow N (E N) := fun a => a.tube.π
def lapMean : Slow N ℝ := fun a => Lap a.d.p

lemma mean_reg (hc : z.2 ∈ c.base.d.closed) :
    ContDiffAt ℝ ∞ (along meanField c) z :=
  ((c.base.valid.mean_smooth _ hc).comp (f := Prod.snd) z contDiffAt_snd).add
    (contDiffAt_fst.mul ((c.smooth _ hc).comp (f := Prod.snd) z contDiffAt_snd))

lemma dir_tame (P : Pool N) :
    Tame (fun a : Spot P => a.x) (fun a => a.c.g) := by
  refine ⟨fun a => a.c.smooth _ a.closed,fun k => ?_⟩
  obtain ⟨C,hC,h⟩ := P.directions.2 k
  refine ⟨C,hC,fun a => ?_⟩
  rcases a.dir with hg|hg
  · simpa only [sub_zero] using (h _ a.member _ hg k le_rfl _ a.closed).le
  rw [hg]
  simpa using hC.le

lemma mean_seen : Seen b meanField := by
  have hu : Tame (fun a : Spot P => a.x) (fun a => a.c.base.d.p) := by
    refine ⟨fun a => a.c.base.valid.mean_smooth _ a.closed,fun k => ?_⟩
    obtain ⟨C,hC,h⟩ := Mobile.means P.compact k
    exact ⟨C,hC,fun a => h _ a.member _ a.closed⟩
  exact ((hu.comp (F := fun _ => Prod.snd) (a := Spot.point) (spots_space P)).plus
    ((spots_time P).mul ((dir_tame P).comp (F := fun _ => Prod.snd) (a := Spot.point) (spots_space P)))).reindex b

lemma gap_seen : Seen b gapField := by
  apply unvaried b (fun _ _ => rfl)
  refine ⟨fun i => (b i).c.base.valid.gap_smooth _ (b i).closed,fun k => ?_⟩
  obtain ⟨C,hC,h⟩ := Mobile.gaps P.compact k
  exact ⟨C,hC,fun i => h _ (b i).member _ (b i).closed⟩

lemma lap_seen : Seen b lapMean := (mean_seen b).lap

lemma lap_reg (hc : z.2 ∈ c.base.d.closed) :
    ContDiffAt ℝ ∞ (along lapMean c) z := by
  let L := fun A : E N →L[ℝ] E N →L[ℝ] ℝ =>
    ∑ j : Fin N, A (RefBuild.axis j) (RefBuild.axis j)
  have hl : ContDiff ℝ ∞ L :=
    ContDiff.sum fun _ _ => (contDiff_id.clm_apply contDiff_const).clm_apply contDiff_const
  refine (hl.contDiffAt.comp _ (spatial_reg (spatial_reg (mean_reg hc)))).congr_of_eventuallyEq
    (.of_forall fun w => ?_)
  change Lap (c.run w.1).d.p w.2 = _
  rw [Lap,InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin N) ℝ)]
  exact Finset.sum_congr rfl fun j _ => by
    rw [iteratedFDeriv_two_apply]; simp [RefBuild.axis,spatial,meanField,along]


end Corner.Sample
