module
public import Resonant.Holo.Recover
@[expose] public noncomputable section
namespace Corner.Holo
open Set Filter Topology Metric
open scoped Classical ContDiff Real
set_option autoImplicit false
set_option maxHeartbeats 280000
variable {Y V W : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    {r : ℝ} {z : ℂ}
variable {D α : Type} {e : D → Y} {S : Set Y} {y : Y}
    {L : α → V →L[ℂ] W} {f : Y → V}

lemma strip (hS : IsOpen S) (hy : y ∈ S) (v : Y) :
    ∃ r > 0, ∃ T : Set Y, IsOpen T ∧ y ∈ T ∧
      ∀ x ∈ T, ∀ z ∈ closedBall (0:ℂ) r, x + z • v ∈ S := by
  have hc : Continuous (fun p : Y × ℂ => p.1 + p.2 • v) :=
    continuous_fst.add (continuous_snd.smul continuous_const)
  obtain ⟨r,hr,hm⟩ := nhds_basis_closedBall.mem_iff.mp
    (hc.continuousAt.preimage_mem_nhds (x := (y,0)) (hS.mem_nhds (by simpa)))
  refine ⟨r,hr,ball y r,isOpen_ball,mem_ball_self hr,fun x hx z hz => @hm (x,z) ?_⟩
  change dist (x,z) (y,(0:ℂ)) ≤ r
  exact max_le (mem_ball.mp hx).le (mem_closedBall.mp hz)

omit [NormedSpace ℂ V] [NormedSpace ℂ Y] in
lemma bundle {K : Type} [TopologicalSpace K] [CompactSpace K] (g : Y → K → V)
    (hc : ∀ x ∈ S, ∀ p, ContinuousAt (fun q : Y × K => g q.1 q.2) (x,p)) :
    ∃ F : Y → C(K,V), ContinuousOn F S ∧ ∀ x ∈ S, ∀ p, F x p = g x p := by
  let G : C(↥S × K,V) := ⟨fun q => g q.1.val q.2, continuous_iff_continuousAt.mpr fun q =>
    (hc _ q.1.2 _).comp (f := fun q : ↥S × K => (q.1.val,q.2)) (by fun_prop)⟩
  let F := fun x : Y => if h : x ∈ S then G.curry ⟨x,h⟩ else 0
  refine ⟨F, continuousOn_iff_continuous_domRestrict.mpr ?_, fun x hx p => ?_⟩
  · exact G.curry.continuous.congr fun x => by
      change G.curry x = F x
      simp only [F,dite_eq_left x.2]
  · simp only [F,dite_eq_left hx,ContinuousMap.curry_apply]
    rfl

def Separate (S : Set Y) (e : D → Y) (L : α → V →L[ℂ] W) (f : Y → V) :=
  ∀ x : Y, ∀ i z, x + z • e i ∈ S → ∀ a, DifferentiableAt ℂ
    (fun w : ℂ => L a (f (x + w • e i))) z

def evals (r : ℝ) (L : α → V →L[ℂ] W) (a : Rim r × α) :
    C(Rim r,V) →L[ℂ] W :=
  (L a.2).comp (ContinuousMap.evalCLM ℂ a.1)

def Separates (L : α → V →L[ℂ] W) := ∀ x y, (∀ a, L a x = L a y) → x = y

lemma Separates.rim (he : Separates L) (r : ℝ) : Separates (evals r L) := by
  intro f g h
  ext p
  exact he _ _ fun a => h (p,a)



lemma Separate.rim (hs : Separate S e L f) {T : Set Y} (ho : IsOpen T) (v : Y)
    (ht : ∀ x ∈ T, ∀ z ∈ closedBall (0:ℂ) r, x + z • v ∈ S)
    {F : Y → C(Rim r,V)} (hF : ∀ x ∈ T, ∀ p, F x p = f (x + p.val • v)) :
    Separate T e (evals r L) F := by
  rintro x i z hz ⟨p,a⟩
  have hmem : x + p.val • v + z • e i ∈ S := by
    rw [add_right_comm]
    exact ht _ hz p (sphere_subset_closedBall p.2)
  have hc : Continuous (fun w : ℂ => x + w • e i) :=
    continuous_const.add (continuous_id.smul continuous_const)
  apply (hs _ _ _ hmem a).congr_of_eventuallyEq
  filter_upwards [hc.continuousAt.preimage_mem_nhds (x := z) (ho.mem_nhds hz)] with w hw
  change L a (F (x + w • e i) p) = _
  rw [hF _ hw,add_right_comm]


end Corner.Holo
