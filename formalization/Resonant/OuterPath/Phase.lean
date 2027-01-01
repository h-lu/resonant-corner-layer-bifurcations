module
public import Resonant.OuterPath.Rate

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


def depthVar : Slow N ℝ := fun a => depth a.d
def edgeFoot : Slow N (E N) := fun a => foot a.d

def NearWall (M : Setup N) (p : Spot M.P) := bdryDist p.c.base.d p.x ≤ 2*M.r

lemma coords_seen (hb : ∀ i, NearWall M (b i)) : Seen b (fun a => coords a.d) := by
  apply unvaried b (fun _ _ => rfl)
  refine ⟨fun i => ((M.wall _ (b i).member).regular (b i).c.base.valid
    (lt_of_le_of_lt (hb i) M.gap)).1,fun k => ?_⟩
  obtain ⟨C,hC,h⟩ := Shore.bounds M.P.compact M.wall M.gap k
  exact ⟨C,hC,fun i => h _ (b i).member _ (hb i)⟩

lemma depth_seen (hb : ∀ i, NearWall M (b i)) : Seen b depthVar :=
  (coords_seen hb).post contDiff_snd

lemma foot_seen (hb : ∀ i, NearWall M (b i)) : Seen b edgeFoot :=
  (coords_seen hb).post contDiff_fst

lemma phase_near (hb : ∀ i, Far M (b i)) (hw : ∀ i, NearWall M (b i)) :
    Seen b (distance M) := by
  have ht := ((depth_seen hw).post M.cut.gate.reg).tame
  have hr := ((mass_stable M).bound hb).tame
  exact (ht.mul (hr.mul (depth_seen hw).tame)).plus ((Tame.const 1 _).minus ht)

lemma phase_far (hw : ∀ i, ¬ NearWall M (b i)) : Seen b (distance M) := by
  refine (Tame.const (1:ℝ) (fun i => (b i).point)).congr fun i => ?_
  have h := phase_flat (b i).c.base.valid M.cut.gate (lt_of_not_ge (hw i))
  exact (continuousAt_snd : ContinuousAt Prod.snd (b i).point).eventually h

lemma phase_stable (M : Setup N) : Stable M (distance M) := by
  refine ⟨fun _ hc z hz => ((M.phase hc).scale _ hz).comp (f := Prod.snd) z
    contDiffAt_snd,fun {ι b} hb => ?_⟩
  refine split_seen (π := fun i => NearWall M (b i)) ?_ ?_
  · exact phase_near (fun i => hb _) (fun i => i.property)
  exact phase_far (fun i => i.property)

lemma phase_lower (M : Setup N) : ∃ c > 0, ∀ d ∈ M.P.S, ∀ x ∈ M.distant d,
    M.r ≤ bdryDist d x → c ≤ phase d M.η x := by
  obtain ⟨c,hc,h⟩ := M.lower_rate
  have hr := M.pos
  refine ⟨min 1 (c*M.r),by positivity,fun d hd x hx ht => ?_⟩
  rcases lt_or_ge (2*M.r) (bdryDist d x) with he|he
  · rw [(phase_flat (M.P.compact.1 _ hd) M.cut.gate he).eq_of_nhds]
    exact min_le_left .. 
  have hn := (M.wall _ hd).inside (M.P.compact.1 _ hd) (he.trans_lt M.gap) hx.1
  have h₁ : M.r ≤ depth d x := ht.trans hn.ge
  have hm := mul_le_mul (h _ hd _ hx) h₁ (by positivity) (hc.le.trans (h _ hd _ hx))
  have hp : min 1 (c*M.r) ≤ rate d x * depth d x := (min_le_right ..).trans hm
  have he₁ : min 1 (c*M.r) ≤ 1 := min_le_left ..
  have ha : 0 ≤ M.η (depth d x) := M.cut.gate.lo _
  have ha' : M.η (depth d x) ≤ 1 := M.cut.gate.hi _
  rw [phase]
  nlinarith only [mul_le_mul_of_nonneg_left hp ha,
    mul_le_mul_of_nonneg_left he₁ (sub_nonneg.mpr ha')]


end Corner.OuterPath
