module
public import Resonant.WavePhase.Blend

@[expose] public noncomputable section
namespace Corner.WavePhase
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open RayPath (State spatial Symbol)
variable {n m : ℕ} {x y p q v w : E n} {r t h C : ℝ} {z : State n} {A : Symbol n}

def shell (n : ℕ) := {p : E n | ‖p‖ ∈ Icc (1/2:ℝ) 2}
lemma shell_compact (n : ℕ) : IsCompact (shell n) :=
  (isCompact_closedBall (0:E n) 2).of_isClosed_subset
    (isClosed_Icc.preimage continuous_norm)
    fun p hp => by rw [mem_closedBall,dist_zero_right]; exact hp.2

structure Phase (A : Symbol n) where
  S : State n → ℝ
  smooth : ContDiff ℝ ∞ S
  center : ∀ p, spatial S (0,p) = p
  tail : ∀ z, 3 ≤ ‖z.2‖ → S =ᶠ[𝓝 z] linear
  exactOn : ∀ p ∈ shell n, ∀ᶠ z in 𝓝 ((0,p) : State n),
    A.H (z.1,spatial S z) = ‖z.2‖^2

theorem exists_phase (A : Symbol n) : Nonempty (Phase A) := by
  let U := {z | A.Near z ∧ ‖z.2‖ < 3}
  let K := ({0} : Set (E n)) ×ˢ shell n
  have hk : IsCompact K := isCompact_singleton.prod (shell_compact _)
  have hu (z) (hz : z ∈ K) : U ∈ 𝓝 z := by
    rcases z with ⟨x,p⟩
    obtain ⟨rfl,hp⟩ : x = 0 ∧ p ∈ shell n := hz
    have hn := norm_pos_iff.mp (show 0 < ‖p‖ by linarith [hp.1])
    exact ((A.center hn).2.eventually_nhds).and
      (continuous_snd.norm.continuousAt.eventually (gt_mem_nhds
        (show ‖((0:E n),p).2‖ < (3:ℝ) from hp.2.trans_lt (by norm_num))))
  obtain ⟨χ,hχ,_,ht,h₁⟩ := cutoff hk hu
  have hv : ∀ z ∈ tsupport χ, A.Near z := fun _ hz => (ht hz).1
  refine ⟨⟨blend A χ,blend_reg hχ hv,blend_center hχ hv,fun z hz =>
    skip A (fun h => hz.not_gt (ht h).2),?_⟩⟩
  intro p hp
  have hm : blend A χ =ᶠ[𝓝 (0,p)] A.phase := by
    filter_upwards [h₁ (0,p) ⟨rfl,hp⟩] with z hz
    simp [blend,hz]
  filter_upwards [hm.eventually_nhds,hu (0,p) ⟨rfl,hp⟩] with z hh hz
  rw [spatial_eq hh]
  exact hz.1.eikonal

end Corner.WavePhase
