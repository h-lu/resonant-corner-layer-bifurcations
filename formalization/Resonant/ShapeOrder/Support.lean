module
public import Resonant.ShapeOrder.Trace

@[expose] public noncomputable section
namespace Corner.ShapeOrder
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}
open ShapeStrip GroundForm
variable {B : Block v P} {u : graph S.A} {σ τ : Bool} {γ D : ℝ}
variable {m₁ m₂ : ℕ} {κ : Bool} {e : ℝ}
variable {F G H J : Family}

open ShapeSpeed

lemma rate_smooth (H : B.Regular ρ h) (S : Scale) (σ : Bool) (i j : Axis) :
    ContDiff ℝ ∞ (rate B S σ (ρ,h) i j) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  have hm : ContDiffAt ℝ ∞ (Function.uncurry (matrix B S i j)) (path σ (ρ,h) 0,p) := by
    rw [basepoint]
    exact H.corrected_at S p i j
  have hh : ContDiffAt ℝ ∞ (Function.uncurry fun p : Plane =>
      fun t => matrix B S i j (path σ (ρ,h) t) p) (p,0) :=
    hm.comp (f := fun q : Plane × ℝ => (path σ (ρ,h) q.2,q.1)) (p,0)
      (((smooth_path σ (ρ,h)).comp contDiff_snd).prodMk contDiff_fst).contDiffAt
  exact (hh.fderiv (g := fun _ => (0:ℝ)) (m := ∞) contDiffAt_const
    (by simp)).clm_apply contDiffAt_const

lemma rate_slab (H : B.OpenAt ρ h) (S : Scale) (σ : Bool) (i j : Axis) :
    Slab h (rate B S σ (ρ,h) i j) := by
  have hu : Tendsto (path σ (ρ,h)) (𝓝 0) (𝓝 (ρ,h)) := by
    simpa using (smooth_path σ (ρ,h)).continuous.tendsto 0
  refine ⟨rate_smooth H.self_of_nhds S σ i j,fun z x => ?_,fun p hp => ?_⟩
  · apply Filter.EventuallyEq.deriv_eq
    filter_upwards [hu.eventually H] with t ht
    exact (ht.corrected S i j).per z x
  have hs : ContinuousAt (fun q : Plane => 2*Rlog q.2) (ρ,h) :=
    continuousAt_const.mul ((OpTime.log_smooth H.self_of_nhds.hp).continuousAt.comp
      (f := Prod.snd) (x := (ρ,h)) continuousAt_snd)
  have he : (fun t => matrix B S i j (path σ (ρ,h) t) p) =ᶠ[𝓝 0] fun _ => (0:ℝ) := by
    filter_upwards [hu.eventually H,hu.eventually
      (hs.eventually (gt_mem_nhds (lt_of_not_ge hp)))] with t ht hx
    exact (ht.corrected S i j).off _ (not_le_of_gt hx)
  exact he.deriv_eq.trans (deriv_const _ _)

def system (B : Block v P) (S : Scale) (a : Option Bool) (q : Plane) : Array3 :=
  fun i j => trace a (matrix B S i j) q

lemma system_slab (H : B.OpenAt ρ h) (S : Scale) (a : Option Bool) (i j : Axis) :
    Slab h (system B S a (ρ,h) i j) := by
  cases a with
  | none => exact H.self_of_nhds.corrected S i j
  | some σ => exact rate_slab H S σ i j

lemma system_symm (B : Block v P) (S : Scale) (a : Option Bool) (q : Plane) (i j : Axis) :
    system B S a q i j = system B S a q j i := by
  unfold system
  rw [show matrix B S i j = matrix B S j i by funext p; exact corrected_symm S _ _ i j]

end Corner.ShapeOrder
