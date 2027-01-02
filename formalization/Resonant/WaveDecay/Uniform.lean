module
public import Resonant.WaveDecay.Recursion

@[expose] public noncomputable section
namespace Corner.WaveDecay
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open RayPath (State spatial Symbol)
variable {n m : ℕ} {x y p q v w : E n} {r t h C : ℝ} {z : State n} {A : Symbol n}
open PathCalc (Arc path primitive post)
open WavePhase (Phase Chord linear)
open Virial (divergence)
open Physical (standard)
variable {F : Phase A} {b : Chord n} {u : E n × E n} {k : ℕ} {θ : ℝ}
variable {a : Param n} {f g : E n → ℝ} {X : E n → E n}

structure Region (F : Phase A) (r : ℝ) : Prop where
  pos : 0 < r
  good : ∀ x ∈ closedBall (0:E n) r, ∀ y ∈ closedBall (0:E n) r, F.Good (x,y)

lemma region (F : Phase A) : ∃ r, Region F r := by
  obtain ⟨r,hr,he⟩ := Metric.nhds_basis_closedBall.mem_iff.mp F.good
  exact ⟨r,hr,fun x hx y hy => he (by rw [mem_closedBall,Prod.dist_eq]; exact max_le hx hy)⟩

namespace Region
variable (H : Region F r)
include H

lemma pair (hx : x ∈ closedBall (0:E n) r) (hy : y ∈ closedBall (0:E n) r) :
    Good F (x,y) := ⟨H.good x hx y hy,H.good x hx x hx,H.good y hy y hy⟩

lemma estimate (k : ℕ) : ∃ C > 0, ∀ x ∈ closedBall (0:E n) r, ∀ y ∈ closedBall (0:E n) r,
    ∀ v : E n, ‖v‖ ≤ 1 → ∀ p, ‖p‖ ≤ 3 →
      |result F k (((x,y),v),p)| ≤ C*‖x-y‖ := by
  let S := closedBall (0:E n) r
  let D := ((S ×ˢ S) ×ˢ closedBall (0:E n) 1) ×ˢ closedBall (0:E n) 3
  have hs : IsCompact S := isCompact_closedBall ..
  have hc : IsCompact D := ((hs.prod hs).prod (isCompact_closedBall ..)).prod (isCompact_closedBall ..)
  have ht : LocallyLipschitzOn D (result F k) := by
    intro a ha
    obtain ⟨K,t,ht,h⟩ := ((reg (H.pair ha.1.1.1 ha.1.1.2) a.1.2 a.2 k).of_le
      (m := 1) (by simp)).exists_lipschitzOnWith
    exact ⟨K,t,mem_nhdsWithin_of_mem_nhds ht,h⟩
  obtain ⟨K,hK⟩ := ht.exists_lipschitzOnWith_of_compact hc
  refine ⟨(K:ℝ)+1,by positivity,fun x hx y hy v hv p hp => ?_⟩
  have hv' : v ∈ closedBall (0:E n) 1 := by simpa
  have hp' : p ∈ closedBall (0:E n) 3 := by simpa
  have he := hK.norm_sub_le (x := (((x,y),v),p)) ⟨⟨⟨hx,hy⟩,hv'⟩,hp'⟩
    (y := (((y,y),v),p)) ⟨⟨⟨hy,hy⟩,hv'⟩,hp'⟩
  simp [vanish (H.good y hy y hy),Real.norm_eq_abs,Prod.norm_def] at he
  exact he.trans (mul_le_mul_of_nonneg_right (by simp) (norm_nonneg _))

end Region

end Corner.WaveDecay
