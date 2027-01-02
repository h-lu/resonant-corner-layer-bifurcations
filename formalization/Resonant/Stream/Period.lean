module
public import Resonant.Stream.Coverage

@[expose] public noncomputable section
namespace Corner.Stream
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 500000
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {F : X → X} {g u : ℝ → X} {K L : ℝ≥0} {a b c r s t : ℝ}
variable {D : Set X} {x y z : X}


lemma isolated (hg : Path F g) (hm : F (g 0) ≠ 0) :
    ∃ ε > 0, ∀ t > 0, g t = g 0 → ε ≤ t := by
  have ht := (hg 0).eventually_ne (c := g 0) hm
  rw [eventually_nhdsWithin_iff] at ht
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff_ball.mp ht
  refine ⟨ε,hε,fun t hp h => le_of_not_gt fun hh => ?_⟩
  have hb : t ∈ ball (0:ℝ) ε := by rwa [mem_ball,Real.dist_eq,sub_zero,abs_of_pos hp]
  exact he t hb hp.ne' h

lemma least (hg : Path F g) (hm : F (g 0) ≠ 0) (hr : ∃ t > 0, g t = g 0) :
    ∃ p > 0, g p = g 0 ∧ ∀ t > 0, g t = g 0 → p ≤ t := by
  obtain ⟨a,ha,h⟩ := hr
  obtain ⟨ε,hε,he⟩ := isolated hg hm
  have hc := (isCompact_Icc (a := ε) (b := a)).inter_right
    (isClosed_eq hg.diff.continuous (continuous_const (y := g 0)))
  obtain ⟨p,⟨hp,hg⟩,hl⟩ := hc.exists_isMinOn ⟨a,⟨he a ha h,le_rfl⟩,h⟩ continuousOn_id
  refine ⟨p,hε.trans_le hp.1,hg,fun t ht hh => ?_⟩
  rcases le_total t a with h|h
  · exact hl ⟨⟨he t ht hh,h⟩,hh⟩
  exact hp.2.trans h

lemma first_inj (hg : Path F g) (H : Ready F)
    (hl : ∀ t > 0, g t = g 0 → a ≤ t) : InjOn g (Ico 0 a) := by
  have hd (s t : ℝ) (hs : s ∈ Ico 0 a) (ht : t ∈ Ico 0 a) (he : g s = g t) : s ≤ t := by
    by_contra! h
    have hp := hg.periodic H he 0
    rw [zero_add] at hp
    linarith [hl (s-t) (sub_pos.mpr h) hp,hs.2,ht.1]
  exact fun _ hs _ ht he => le_antisymm (hd _ _ hs ht he) (hd _ _ ht hs he.symm)

theorem Regular.closed [CompleteSpace X] (H : Regular F D)
    (hk : IsCompact D) (hc : IsConnected D) :
    ∃ g a, Path F g ∧ range g = D ∧ 0 < a ∧ Function.Periodic g a ∧ InjOn g (Ico 0 a) := by
  obtain ⟨x,hx⟩ := hc.1
  obtain ⟨g,he,hg⟩ := H.field.exists_path x
  subst x
  have hr := H.full hc.2 hg hx
  obtain ⟨a,ha,h₀,hl⟩ := least hg (H.moving _ hx) (H.returns hk hg hr)
  have hp := hg.periodic H.field h₀
  rw [sub_zero] at hp
  exact ⟨g,a,hg,hr,ha,hp,first_inj hg H.field hl⟩


end Corner.Stream
