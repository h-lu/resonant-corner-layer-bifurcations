module
public import Resonant.OuterPath.Defect

@[expose] public noncomputable section
namespace Corner.OuterPath
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Outside RefBuild Mobile Shore Sample NormalODE
variable {N : ℕ} {d e : Data N} {x y : E N} {s t r : ℝ} {i j k m : ℕ}
    {p q g : Field N} {ι κ X Y Z : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {c : Sample.Path N} {z : ℝ × E N}
    {F : Slow N X} {G : Slow N Y} {A B : Slow N ℝ}
    {W H : Profile N} {V : Line}
variable {M : Setup N} {b : ι → Spot M.P}


def normalFlux (M : Setup N) (A : Slow N ℝ) : Slow N ℝ :=
  fun a => flux (mass a) (distance M a) (A a)

lemma Stable.flux (h : Stable M A) : Stable M (normalFlux M A) := by
  have ht := (h.diff.pair (phase_stable M).grad).post
    (f := fun z : (E N →L[ℝ] ℝ) × E N => -z.1 z.2)
    (contDiff_fst.clm_apply contDiff_snd).neg
  unfold normalFlux RefBuild.flux
  simp_rw [div_eq_mul_inv]
  exact ht.mul (mass_sq_inv M)

def projectWall (c : Sample.Path N) (z : ℝ × E N) := (z.1,foot c.base.d z.2)

def atWall (a : Spot M.P) : Spot M.P :=
  {a with x := foot a.c.base.d a.x
          closed := frontier_subset_closure (foot_info a.c.base.valid a.x).1}

lemma wall_far (M : Setup N) (a : Spot M.P) : Far M (atWall a) :=
  M.wall_distant a.member (foot_info a.c.base.valid a.x).1

lemma projected (h : Stable M A) (hw : ∀ i, NearWall M (b i)) :
    Seen b (fun a => A a ∘ foot a.d) := by
  have ht : Tame (fun i => (b i).point) (fun i => projectWall (b i).c) :=
    ((spots_time M.P).reindex b).pair (foot_seen hw).tame
  exact Tame.comp (a := fun i => (b i).point) (F := fun i => projectWall (b i).c)
    (h.bound (b := atWall ∘ b) fun _ => wall_far M _).tame ht

lemma edge_seen (hw : ∀ i, NearWall M (b i)) : Seen b (edge M) := by
  have hχ := (depth_seen hw).post (f := fun s => -M.χb s) M.cut.wallCut.2.1.neg
  exact hχ.mul (projected (base_stable M).flux hw)

lemma edge_null (M : Setup N) (c : Sample.Path N) {z : ℝ × E N}
    (hz : M.r < bdryDist c.base.d z.2) : along (edge M) c =ᶠ[𝓝 z] 0 := by
  filter_upwards [(continuousAt_snd : ContinuousAt Prod.snd z).eventually
    ((continuous_infDist_pt _).continuousAt.eventually (lt_mem_nhds hz))] with w hw
  change amplitude (c.run w.1).d M.η M.χb w.2 = 0
  rw [RefBuild.amplitude,Setup.χb,cut_off M.cut.wallCut ((le_of_lt hw).trans
    (foot_ray (c.run w.1).valid w.2).2.ge),neg_zero,zero_mul]

lemma edge_out (hw : ∀ i, ¬ NearWall M (b i)) : Seen b (edge M) := by
  refine (Tame.const (0:ℝ) (fun i => (b i).point)).congr fun i => ?_
  exact edge_null M (b i).c (M.cut.gate.tight.trans (lt_of_not_ge (hw i)))

lemma edge_reg (M : Setup N) (hc : c.base.d ∈ M.P.S) (z : ℝ × E N) :
    ContDiffAt ℝ ∞ (along (edge M) c) z := by
  rcases le_or_gt (bdryDist c.base.d z.2) (2*M.r) with h|h
  · have hu := ((M.wall _ hc).regular c.base.valid (h.trans_lt M.gap)).1
    have hχ := M.cut.wallCut.2.1.contDiffAt.comp (f := depth c.base.d) z.2 hu.snd
    have hf := (base_stable M).flux.joint c hc (projectWall c z)
      (wall_off c.base.valid (foot_info c.base.valid z.2).1)
    have hp : ContDiffAt ℝ ∞ (projectWall c) z := contDiffAt_fst.prodMk
      (hu.fst.comp (f := Prod.snd) z contDiffAt_snd)
    exact (hχ.comp (f := Prod.snd) z contDiffAt_snd).neg.mul (hf.comp z hp)
  exact contDiffAt_const.congr_of_eventuallyEq (edge_null M c (M.cut.gate.tight.trans h))

lemma edge_stable (M : Setup N) : Stable M (edge M) := by
  refine ⟨fun c hc z _ => edge_reg M hc z,fun {ι b} _ => ?_⟩
  refine split_seen (π := fun i => NearWall M (b i)) ?_ ?_
  · exact edge_seen (fun i => i.property)
  exact edge_out (fun i => i.property)


end Corner.OuterPath
