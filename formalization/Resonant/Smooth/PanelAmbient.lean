module
public import Resonant.Smooth.PanelFace
public import Resonant.Smooth.PanelComposition
public import Resonant.Smooth.Combine

@[expose] public noncomputable section
namespace Corner.Up
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
open Corner Folds Nonlinear
set_option autoImplicit false
set_option maxHeartbeats 360000
variable {N n : ℕ} {P : Base N} {x a e : E N}
variable {A Y : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {I : Opens Y} {t : Y} {u v : Y → X P} {L : A →L[ℝ] X P}

lemma flat_panel {H : Face A} [FiniteDimensional ℝ A] {b : A} {G : A → Y × E N}
    (hu : ∀ n, Panel I P n u)
    (hc : ∀ᶠ y in 𝓝 b, ContDiffAt ℝ ∞ G y)
    (ht : ∀ᶠ y in 𝓝 b, (G y).1 ∈ I)
    (hm : ∀ᶠ y in 𝓝 b, y ∈ H.pos → (G y).2 ∈ P.d.Ω) :
    ∃ g, (∀ᶠ y in 𝓝 b, ContDiffAt ℝ ∞ g y) ∧
      ∀ᶠ y in 𝓝 b, y ∈ H.above → g y = jointY u (G y) := by
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hc.and (ht.and hm))
  let U := ball b r ∩ H.pos
  have h₁ : closure U ⊆ closedBall b r :=
    (closure_mono inter_subset_left).trans closure_ball_subset_closedBall
  have h₂ : MapsTo (fun y => (G y).2) U P.d.Ω :=
    fun _ hy => (hs (ball_subset_closedBall hy.1)).2.2 hy.2
  have h₃ := h₂.closure_of_continuousOn
    (fun y hy => (hs (h₁ hy)).1.continuousAt.snd.continuousWithinAt)
  have hh := smooth_panel (isOpen_ball.inter H.pos_open) ((convex_ball b r).inter H.pos_convex)
    (G := G) (fun y hy => (hs (h₁ hy)).1)
    (fun y hy => ⟨(hs (ball_subset_closedBall hy.1)).2.1,h₂ hy⟩)
    (fun y hy => ⟨(hs (h₁ hy)).2.1,h₃ hy⟩) hu
  refine Face.local_extension (H := H) (f := jointY u ∘ G) ?_
  filter_upwards [ball_mem_nhds b hr] with y hy hz
  have hi : ball b r ∩ H.above ⊆ closure U := by
    rw [← H.cl_pos]; exact isOpen_ball.inter_closure
  refine (hh y (hi ⟨hy,hz⟩)).mono_of_mem_nhdsWithin ?_
  exact mem_of_superset (inter_mem_nhdsWithin _ (isOpen_ball.mem_nhds hy))
    (inter_comm _ _ ▸ hi)

lemma inner_panel (hu : ∀ n, Panel I P n u) (ht : t ∈ I) (hx : x ∈ P.d.Ω) :
    ∀ᶠ y in 𝓝 (t,x), ContDiffAt ℝ ∞ (jointY u) y := by
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((I.isOpen.prod P.ok.isOpen).mem_nhds (show (t,x) ∈ (I : Set Y) ×ˢ P.d.Ω from ⟨ht,hx⟩))
  have h := smooth_panel (U := ball (t,x) r) isOpen_ball (convex_ball _ _)
    (G := id) (fun _ _ => contDiffAt_id) (fun _ h => hs (ball_subset_closedBall h))
    (fun _ h => ⟨(hs (closure_ball_subset_closedBall h)).1,
      subset_closure (hs (closure_ball_subset_closedBall h)).2⟩) hu
  filter_upwards [ball_mem_nhds (t,x) hr] with y hy
  exact h.contDiffAt (mem_of_superset (isOpen_ball.mem_nhds hy) subset_closure)

lemma local_jointY (hu : ∀ n, Panel I P n u) (ht : t ∈ I) (hx : x ∈ P.d.closed) :
    ∃ g, (∀ᶠ y in 𝓝 (t,x), ContDiffAt ℝ ∞ g y) ∧
      ∀ᶠ y in 𝓝 (t,x), y.2 ∈ P.d.closed → g y = jointY u y := by
  by_cases h : x ∈ P.d.Ω
  · exact ⟨jointY u,inner_panel hu ht h,Eventually.of_forall fun _ _ => rfl⟩
  have hf : x ∈ frontier P.d.Ω := P.ok.isOpen.frontier_eq.symm ▸ ⟨hx,h⟩
  obtain ⟨e,q,hq⟩ := definer P.ok hf
  obtain ⟨g,hg,he⟩ := flat_panel hu (FacePanel.from_c hq P.ok t)
    ((continuous_fst.tendsto (t,(0:E N))).eventually (I.isOpen.eventually_mem ht)) (FacePanel.into hq P.ok t)
  have hh := (FacePanel.to_c hq P.ok t).self_of_nhds.continuousAt.tendsto
  rw [FacePanel.at_base] at hh
  refine ⟨g ∘ FacePanel.rev hq,?_,?_⟩
  · filter_upwards [hh.eventually hg,FacePanel.to_c hq P.ok t] with y hy hz
    exact hy.comp y hz
  · filter_upwards [hh.eventually he,FacePanel.out hq P.ok t] with y hy hz h'
    rw [Function.comp_apply,hy (hz h'),FacePanel.right]


lemma panel_compact {K : Set Y} (hu : ∀ n, Panel I P n u) (hk : IsCompact K) (ho : K ⊆ I) :
    ∃ ψ : Y → Field N, ∀ t ∈ K,
      (∀ x : P.d.closed, ψ t x = u t x) ∧
      ∀ x ∈ P.d.closed, ContDiffAt ℝ ∞ (Function.uncurry ψ) (t,x) := by
  obtain ⟨g,hg⟩ := combine (D := {y : Y × E N | y.2 ∈ P.d.closed})
    (hk.prod P.ok.compact) (jointY u) (fun ⟨_,_⟩ h => local_jointY hu (ho h.1) h.2)
  have he (t) (ht : t ∈ K) (x) (hx : x ∈ P.d.closed) :=
    (hg (t,x) ⟨ht,hx⟩).self_of_nhds
  exact ⟨Function.curry g,fun t ht => ⟨fun x =>
    ((he t ht x x.2).2 x.2).trans (extn_eq _ x.2),fun x hx => (he t ht x hx).1⟩⟩

end Corner.Up
