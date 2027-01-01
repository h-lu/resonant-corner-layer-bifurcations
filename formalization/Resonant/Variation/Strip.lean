module
public import Resonant.Variation.Limit
public import Corner.Variation

/-! On an open time interval and disk, separate smoothness in time
and holomorphy in space, with a zeroth order bound, propagate to all
time derivatives. This step is qualitative, at a single index. -/
@[expose] public noncomputable section
namespace Corner.Variation
open MeasureTheory Set Filter Topology Metric
open scoped ContDiff NNReal Real ComplexConjugate
set_option autoImplicit false
variable {f : ℂ → ℂ} {x w : ℂ} {r R : ℝ}
variable {t a d h C : ℝ} {g : ℝ → ℂ} {F : ℝ → ℂ → ℂ}
variable {I : Set ℝ} {m : Line}

def jet (F : ℝ → ℂ → ℂ) (k : ℕ) (t : ℝ) (z : ℂ) :=
  iteratedDeriv k (fun u => F u z) t

structure Strip (F : ℝ → ℂ → ℂ) (I : Set ℝ) (R : ℝ) : Prop where
  op : IsOpen I
  smooth : ∀ t ∈ I, ∀ z ∈ ball 0 R, ContDiffAt ℝ ∞ (fun u => F u z) t
  holo : ∀ t ∈ I, AnalyticOnNhd ℂ (F t) (ball 0 R)
  bound : ∀ a ∈ I, ∀ r < R, ∃ d > 0, ∃ M, ∀ t ∈ closedBall a d,
    ∀ z ∈ closedBall 0 r, ‖F t z‖ ≤ M

lemma strip_of_disk (ho : IsOpen I) (hd : ∀ t ∈ I, DiskAt F m t R)
    (hc : ∀ t ∈ I, ∀ z : ℂ, ‖z‖ < R → ‖F t z‖ ≤ C) : Strip F I R := by
  have hz {z : ℂ} (h : z ∈ ball 0 R) : ‖z‖ < R := by simpa using h
  refine ⟨ho,fun t ht z h => ((hd t ht).2.2 z (hz h)).2.1,
    fun t ht z h => ((hd t ht).2.2 z (hz h)).1,?_⟩
  intro a ha r hr
  obtain ⟨d,hp,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds ha)
  exact ⟨d,hp,C,fun t ht z h => hc t (hs ht) z (hz (closedBall_subset_ball hr h))⟩

namespace Strip
variable (p : Strip F I R)
include p

lemma box (ha : a ∈ I) (hr : r < R) : ∃ d C, Box F a d r C := by
  obtain ⟨d,hd,M,hM⟩ := p.bound a ha r hr
  obtain ⟨s,hs,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (p.op.mem_nhds ha) (closedBall_mem_nhds a hd))
  rw [show s = 2*(s/2) by ring] at hsub
  exact ⟨s/2,max 0 M,half_pos hs,le_max_left _ _,
    fun z hz t ht => p.smooth t (hsub ht).1 z (closedBall_subset_ball hr hz),
    fun t ht => (p.holo t (hsub ht).1).mono (closedBall_subset_ball hr),
    fun t ht z hz => (hM t (hsub ht).2 z hz).trans (le_max_right ..)⟩

lemma derivative : Strip (dt F) I R := by
  refine ⟨p.op,fun t ht z hz => (p.smooth t ht z hz).derivWithin
    (by simp : (∞:ℕ∞ω)+1 ≤ ∞),?_,?_⟩
  · intro a ha z hz
    obtain ⟨r,hz',hr⟩ := exists_between (mem_ball.mp hz)
    obtain ⟨s,hrs,hs⟩ := exists_between hr
    obtain ⟨d,C,b⟩ := p.box ha hs
    exact b.limit_analytic hrs (mem_closedBall_self b.pos.le) _ (mem_ball.mpr hz')
  · intro a ha r hr
    obtain ⟨s,hrs,hs⟩ := exists_between hr
    obtain ⟨d,C,b⟩ := p.box ha hs
    exact ⟨d,b.pos,b.limit_bound hrs⟩

lemma jets (k : ℕ) : Strip (jet F k) I R := by
  induction k with
  | zero => rwa [show jet F 0 = F from by funext t z; simp [jet]]
  | succ k ih =>
    rw [show jet F (k+1) = dt (jet F k) from by funext t z; rw [jet,iteratedDeriv_succ]; rfl]
    exact ih.derivative

end Strip
end Corner.Variation
