module
public import Resonant.OuterPath.Phase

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


def rateGrad : Slow N (E N) := fun a => gradient (rate a.d)
def depthGrad : Slow N (E N) := fun a => gradient (depth a.d)
def localErr : Slow N ℝ := fun a => localDefect (rate a.d) (depth a.d)

lemma local_seen (hb : ∀ i, Far M (b i)) (hw : ∀ i, NearWall M (b i)) : Seen b localErr := by
  have hm : Seen b rateGrad := (mass_stable M).grad.bound hb
  have hn : Seen b depthGrad :=
    (depth_seen hw).diff.post (InnerProductSpace.toDual ℝ (E N)).symm.contDiff
  have h₁ := (hm.pair hn).post (f := fun z : E N × E N => 2*inner ℝ z.1 z.2)
    (contDiff_const.mul (contDiff_fst.inner ℝ contDiff_snd))
  have h₂ := ((depth_seen hw).mul ((mass_inv M).bound hb)).mul
    (hm.post (f := fun x : E N => ‖x‖^2) (contDiff_id.norm_sq ℝ))
  unfold localErr localDefect
  simp_rw [div_eq_mul_inv]
  exact h₁.tame.plus h₂.tame

def Short (M : Setup N) (p : Spot M.P) := bdryDist p.c.base.d p.x < M.r

lemma defect_near (hb : ∀ i, Far M (b i)) (hw : ∀ i, Short M (b i)) :
    Seen b (err M) := by
  have hn : ∀ i, NearWall M (b i) := fun i =>
    (le_of_lt (hw i)).trans M.cut.gate.tight.le
  refine (local_seen hb hn).tame.congr fun i => ?_
  have h := (M.wall _ (b i).member).defect_near (b i).c.base.valid M.cut.gate
    (M.cut.gate.tight.trans M.gap) (hw i) (M.off _ (hb i))
  exact (continuousAt_snd : ContinuousAt Prod.snd (b i).point).eventually h

lemma phase_inv (hb : ∀ i, Far M (b i)) (hw : ∀ i, ¬ Short M (b i)) :
    Seen b (fun a x => (distance M a x)⁻¹) := by
  obtain ⟨c,hc,h⟩ := phase_lower M
  exact positive (g := Inv.inv) ((phase_stable M).bound hb).tame
    ⟨c,hc,fun i => h _ (b i).member _ (hb i) (le_of_not_gt (hw i))⟩
    (fun _ ht => contDiffAt_id.inv ht.ne')

lemma defect_far (hb : ∀ i, Far M (b i)) (hw : ∀ i, ¬ Short M (b i)) :
    Seen b (err M) := by
  have hh := ((phase_stable M).grad.bound hb).post
    (f := fun x : E N => ‖x‖^2) (contDiff_id.norm_sq ℝ)
  have hs := ((mass_stable M).bound hb).post (f := fun t => t^2) (contDiff_id.pow _)
  refine ((hh.tame.minus hs.tame).mul (phase_inv hb hw).tame).congr fun i => ?_
  obtain ⟨c,hc,h⟩ := phase_lower M
  have hm := (hc.trans_le (h _ (b i).member _ (hb i) (le_of_not_gt (hw i)))).ne'
  have he := ((M.phase (b i).member).scale _ (M.off _ (hb i))).continuousAt.eventually_ne hm
  filter_upwards [(continuousAt_snd : ContinuousAt Prod.snd (b i).point).eventually he] with z hz
  change defect (b i).c.base.d M.η z.2 = _
  rw [RefBuild.defect,ite_eq_right hz,speed_grad,div_eq_mul_inv]
  rfl

lemma err_stable (M : Setup N) : Stable M (err M) := by
  refine ⟨fun _ hc z hz => ((M.phase hc).defect _ hz).comp (f := Prod.snd) z
    contDiffAt_snd,fun {ι b} hb => ?_⟩
  refine split_seen (π := fun i => Short M (b i)) ?_ ?_
  · exact defect_near (fun i => hb _) (fun i => i.property)
  exact defect_far (fun i => hb _) (fun i => i.property)


end Corner.OuterPath
