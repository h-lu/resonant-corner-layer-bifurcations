module
public import Resonant.PairResolvent.Bound

@[expose] public noncomputable section
namespace Corner.PairResolvent
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}
open ShapeStrip GroundBand Rayleigh
variable {B : Block v P} {u : graph S.A} {σ τ : Bool} {γ D : ℝ}
open Rungs ShapeSpeed
open Passage (ix)
variable {A E : ℝ} {Q : Problem S} {R : Resolution Q} {N : ℕ}
open PairContour (form)
open ShapePair
variable {ξ : ℂ}

def coercive (ρ h : ℝ) := min 1 ((h*ρ)^2) / 2

lemma coercive_pos (hr : 0 < ρ) (hh : 0 < h) : 0 < coercive ρ h :=
  div_pos (lt_min one_pos (sq_pos_of_pos (mul_pos hh hr))) (by norm_num)

lemma floor (H : GroundBand.Comparison v S M h γ C) (m : ℕ) :
    Lower (operator S M h m) (coercive M.ρ h) S.d := by
  have F : Rungs.Arc S M h (GroundBand.margin S γ) :=
    ⟨H.valid,H.small,(margin_le H.ground).trans (by norm_num)⟩
  intro u
  have he := (F.problem (right_mem_Icc.mpr zero_le_one) m).bound u
  change coercive M.ρ h * ‖u‖^2 ≤ (⟪u,Rungs.family S M h 1 m u⟫_ℂ).re + S.d * ‖J S.A u‖^2 at he
  rwa [endpoint] at he

def center (v : Normal) (ρ h : ℝ) (n m : ℕ) := -v.a + (h*ρ*n)^2 + (h*m)^2

def onCircle (v : Normal) (ρ h A : ℝ) (n m : ℕ) (θ : ℝ) :=
  (center v ρ h n m : ℂ) + Variation.point (width A h) θ

structure Safe (T : Op S) (ρ h : ℝ) (ξ : ℂ) : Prop where
  inv : (form T ξ).IsInvertible
  bound : ‖(form T ξ).inverse‖ ≤ price (coercive ρ h) (|S.d|+‖ξ‖) (h^2)

lemma safe (H : ShapeSpeed.Control B S (ρ,h) γ C D)
    (hs : Space ρ h γ (coefficient S γ C) n) (hc : center v ρ h n m ≤ γ/4) (θ : ℝ) :
    Safe (B.op S m (ρ,h)) ρ h (onCircle v ρ h (coefficient S γ C) n m θ) := by
  let b := H.valid.bound S
  obtain ⟨R⟩ := resolve (b.problem m)
  have he : Marks R (B.levels ρ) h m := marks H.ground.potential b R (fun k => H.ordered k m)
  have hh := H.valid.hp
  have hr : 0 < ρ := H.valid.rho
  have hw := width_pos H.coefficient_pos hh
  have hb : h^2 ≤ width (coefficient S γ C) h := by
    unfold width
    linarith only [mul_pos H.coefficient_pos (sq_pos_of_pos hh)]
  have hg : Gap R (onCircle v ρ h (coefficient S γ C) n m θ) (h^2) :=
    fun k => (ShapePair.margin H hs hc).distance he hb k (Variation.point_norm hw θ)
  exact ⟨hg.inv (sq_pos_of_pos hh),hg.bound (sq_pos_of_pos hh) (floor H.toComparison m)
    (coercive_pos hr hh)⟩

end Corner.PairResolvent
