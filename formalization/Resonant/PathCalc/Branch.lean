module
public import Resonant.PathCalc.Small

@[expose] public noncomputable section
namespace Corner.PathCalc
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 440000
variable {T X Y Z : Type} [TopologicalSpace T] [CompactSpace T]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] {f : X → Y} {n m : ℕ}

variable [CompleteSpace X] [CompleteSpace Y] {F : X × Y → Y} {x : X}

theorem branch (hf : ∀ᶠ p in 𝓝 (x,0), ContDiffAt ℝ ∞ F p)
    (hz : ∀ᶠ y in 𝓝 (0:Y), F (x,y) = 0) :
    small F x = 0 ∧
      ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ (small F) z ∧ F (z,small F z) = small F z := by
  have hs : ∀ᶠ p in 𝓝 (x,0), ContDiffAt ℝ ∞ (problem F) p :=
    hf.mono fun _ h => contDiffAt_fst.prodMk (contDiffAt_snd.sub h)
  obtain ⟨G,hi,hj⟩ := inverse hs (nonsingular (hf.self_of_nhds.differentiableAt (by simp)) hz)
  have he : problem F (x,0) = (x,0) := by simp [problem,hz.self_of_nhds]
  rw [he] at hj
  have hg : G (x,0) = (x,0) := by
    have := hi.self_of_nhds
    rwa [he] at this
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hi
  let u (z : X) := (G (z,0)).2
  have hu : Tendsto u (𝓝 x) (𝓝 0) := by
    have h : ContDiffAt ℝ ∞ u x :=
      (hj.self_of_nhds.2.comp (f := fun z => (z,(0:Y))) x
        (contDiffAt_id.prodMk contDiffAt_const)).snd
    simpa only [show u x = 0 from congrArg Prod.snd hg] using h.continuousAt.tendsto
  have hj' : ∀ᶠ z in 𝓝 x, problem F (G (z,0)) = (z,0) ∧ ContDiffAt ℝ ∞ G (z,0) :=
    (continuous_id.prodMk (continuous_const (y := (0:Y)))).continuousAt.eventually hj
  have ht : ∀ᶠ z in 𝓝 x, small F z = u z ∧ ContDiffAt ℝ ∞ u z ∧ F (z,u z) = u z := by
    filter_upwards [hj',ball_mem_nhds x hr,hu.eventually (ball_mem_nhds _ hr)]
      with z hj' hz hu
    have h₁ : F (z,u z) = u z := by
      have ha := congrArg Prod.fst hj'.1
      have hb := congrArg Prod.snd hj'.1
      change (G (z,0)).1 = z at ha
      change u z - F (G (z,0)) = 0 at hb
      rw [show G (z,0) = (z,u z) from Prod.ext ha rfl] at hb
      exact (sub_eq_zero.mp hb).symm
    have h₂ (y : Y) (hy : F (z,y) = y) (hn : ‖y‖ ≤ ‖u z‖) : u z = y := by
      have hh : (z,y) ∈ ball (x,(0:Y)) r := by
        rw [mem_ball,Prod.dist_eq,max_lt_iff,dist_zero_right]
        rw [dist_zero_right] at hu
        exact ⟨hz,hn.trans_lt hu⟩
      have h : G (problem F (z,y)) = (z,y) := hb hh
      rw [show problem F (z,y) = (z,0) by simp [problem,hy]] at h
      exact congrArg Prod.snd h
    have hm : closest F z (u z) := by
      refine ⟨h₁,fun y hy => le_of_not_gt fun hn => ?_⟩
      exact hn.ne (congrArg norm (h₂ y hy hn.le)).symm
    have hx := small_spec ⟨_,hm⟩
    exact ⟨(h₂ _ hx.1 (hx.2 _ h₁)).symm,
      (hj'.2.comp (f := fun z => (z,(0:Y))) z (contDiffAt_id.prodMk contDiffAt_const)).snd,h₁⟩
  refine ⟨ht.self_of_nhds.1.trans (congrArg Prod.snd hg),?_⟩
  filter_upwards [ht.eventually_nhds] with z hh
  have ⟨he,hc,hg⟩ := hh.self_of_nhds
  exact ⟨hc.congr_of_eventuallyEq (hh.mono fun _ h => h.1),by rw [he,hg]⟩

end Corner.PathCalc
