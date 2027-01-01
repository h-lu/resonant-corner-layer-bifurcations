module
public import Resonant.Smooth.Coordinates
public import Resonant.Smooth.Family

@[expose] public noncomputable section
namespace Corner.Up
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical
open scoped ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N n : ℕ} {d : Data N} {hd : Geometry d} {O : Opens (E N)} {Ω : Set (E N)}
variable {x y e v a : E N} {r s : ℝ} {f g u V : Field N} {F Φ : E N → E N}
open Folds Nonlinear
variable {P : Base N}
variable {z w : X P} {p q : Fin N → X P}
variable {A B' : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B']
  [NormedSpace ℝ B'] {I : Opens ℝ} {t : ℝ} {u v : ℝ → X P}


lemma flat_germ {H : Face A} [FiniteDimensional ℝ A] {b : A} {G : A → ℝ × E N}
    (hu : ∀ n, Curve I P n u)
    (hc : ∀ᶠ y in 𝓝 b, ContDiffAt ℝ ∞ G y)
    (ht : ∀ᶠ y in 𝓝 b, (G y).1 ∈ I)
    (hm : ∀ᶠ y in 𝓝 b, y ∈ H.pos → (G y).2 ∈ P.d.Ω) :
    ∃ g, (∀ᶠ y in 𝓝 b, ContDiffAt ℝ ∞ g y) ∧
      ∀ᶠ y in 𝓝 b, y ∈ H.above → g y = joint u (G y) := by
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hc.and (ht.and hm))
  let U := ball b r ∩ H.pos
  have h₁ : closure U ⊆ closedBall b r :=
    (closure_mono inter_subset_left).trans closure_ball_subset_closedBall
  have h₂ : MapsTo (fun y => (G y).2) U P.d.Ω :=
    fun _ hy => (hs (ball_subset_closedBall hy.1)).2.2 hy.2
  have h₃ := h₂.closure_of_continuousOn
    (fun y hy => (hs (h₁ hy)).1.continuousAt.snd.continuousWithinAt)
  have hh := smooth_composition (isOpen_ball.inter H.pos_open) ((convex_ball b r).inter H.pos_convex)
    (G := G) (fun y hy => (hs (h₁ hy)).1)
    (fun y hy => ⟨(hs (ball_subset_closedBall hy.1)).2.1,h₂ hy⟩)
    (fun y hy => ⟨(hs (h₁ hy)).2.1,h₃ hy⟩) hu
  refine Face.local_extension (H := H) (f := joint u ∘ G) ?_
  filter_upwards [ball_mem_nhds b hr] with y hy hz
  have hi : ball b r ∩ H.above ⊆ closure U := by
    rw [← H.cl_pos]; exact isOpen_ball.inter_closure
  refine (hh y (hi ⟨hy,hz⟩)).mono_of_mem_nhdsWithin ?_
  exact mem_of_superset (inter_mem_nhdsWithin _ (isOpen_ball.mem_nhds hy))
    (inter_comm _ _ ▸ hi)

lemma inner_germ (hu : ∀ n, Curve I P n u) (ht : t ∈ I) (hx : x ∈ P.d.Ω) :
    ∀ᶠ y in 𝓝 (t,x), ContDiffAt ℝ ∞ (joint u) y := by
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((I.isOpen.prod P.ok.isOpen).mem_nhds (show (t,x) ∈ (I : Set ℝ) ×ˢ P.d.Ω from ⟨ht,hx⟩))
  have h := smooth_composition (U := ball (t,x) r) isOpen_ball (convex_ball _ _)
    (G := id) (fun _ _ => contDiffAt_id) (fun _ h => hs (ball_subset_closedBall h))
    (fun _ h => ⟨(hs (closure_ball_subset_closedBall h)).1,
      subset_closure (hs (closure_ball_subset_closedBall h)).2⟩) hu
  filter_upwards [ball_mem_nhds (t,x) hr] with y hy
  exact h.contDiffAt (mem_of_superset (isOpen_ball.mem_nhds hy) subset_closure)

lemma local_joint (hu : ∀ n, Curve I P n u) (ht : t ∈ I) (hx : x ∈ P.d.closed) :
    ∃ g, (∀ᶠ y in 𝓝 (t,x), ContDiffAt ℝ ∞ g y) ∧
      ∀ᶠ y in 𝓝 (t,x), y.2 ∈ P.d.closed → g y = joint u y := by
  by_cases h : x ∈ P.d.Ω
  · exact ⟨joint u,inner_germ hu ht h,Eventually.of_forall fun _ _ => rfl⟩
  have hf : x ∈ frontier P.d.Ω := P.ok.isOpen.frontier_eq.symm ▸ ⟨hx,h⟩
  obtain ⟨e,q,hq⟩ := definer P.ok hf
  obtain ⟨g,hg,he⟩ := flat_germ hu (hq.from_c P.ok t)
    ((continuous_fst.tendsto (t,(0:E N))).eventually (I.isOpen.eventually_mem ht)) (hq.into P.ok t)
  have hh := (hq.to_c P.ok t).self_of_nhds.continuousAt.tendsto
  rw [hq.to_center] at hh
  refine ⟨g ∘ hq.toPlane,?_,?_⟩
  · filter_upwards [hh.eventually hg,hq.to_c P.ok t] with y hy hz
    exact hy.comp y hz
  · filter_upwards [hh.eventually he,hq.out P.ok t] with y hy hz h'
    rw [Function.comp_apply,hy (hz h'),hq.right]

end Corner.Up

