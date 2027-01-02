module
public import Resonant.ShapeTrial.Divergence

@[expose] public noncomputable section
namespace Corner.ShapeTrial
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open ShapeAmp ShapeFlow ShapePencil
open ShapeODE (Profile Sector Growing)
open Ripple (Limited radial radial_ground)
open ShapeZone (step momentum)
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {S : Scale}
  {a b h t x z r s c C ρ ε δ k : ℝ} {l m n j i : ℕ} {p : Plane}
  {F G U V : Profile} {m₀ : ℤ} {B : ShapeStrip.Block v P}
  {A : Terms} {e : Energy} {Z : Entries} {W : Powers}
  {L : ShapeAmp.Action} {i₀ j₀ : Axis} {α β : ℂ} {f g w u : Wave}
variable {D : Slab I} {q : Window D} {X Y : Window D → Wave} {d r₀ : Window D → ℂ}

def wave (A : Terms) (n : ℕ) (q : Window D) := q.mode (partialWave A n q)

def flow (Z : Entries) (A : Terms) (n : ℕ) (q : Window D) :=
  rows Z n q (partialWave A n q)

def error (v : Normal) (M : Cylinder) (Z : Entries) (A : Terms) (e : Energy)
    (n : ℕ) (q : Window D) :=
  Flux.total v M q.h 1 (q.center v) (wave A (n+2) q) (flow Z A (n+2) q) -
    correction e (n+1) q • wave A (n+2) q

lemma effective (hv : Calibrated v) (hZ : Table I Z) (H : ShapeFlow.Series v I (powers Z) A e)
    (n : ℕ) : ∃ X : Window D → Wave, Bundle X ∧ ∀ q, ∀ M : Cylinder, M.ρ = q.ρ →
    error v M Z A e n q = q.mode ((q.t:ℂ)^(n+2) • X q) := by
  obtain ⟨X,hX,he⟩ := approximate (D := D) hv hZ.powers_ok H (n+1)
  have hx := amp (D := D) H.amp (n+2)
  have hy := hx.act (hZ.rear_ok (n+1)).op
  have hm := limited (mom_power I (n+2)) D
  refine ⟨_,hX.sub (.scale hm (.scale time_bound hy)),fun q M hρ => ?_⟩
  rw [error,wave,flow,total hZ hx hρ,← q.scale,← q.sub]
  congr 1
  rw [smul_sub,← he,smul_smul ((q.t:ℂ)^(n+2)),← mul_pow,q.time_c]
  abel

theorem bulk (hv : Calibrated v) (hZ : Table I Z) (H : ShapeFlow.Series v I (powers Z) A e)
    (n : ℕ) : ∃ C > 0, ∀ q : Window D, ∀ M : Cylinder, M.ρ = q.ρ →
    Flux.Major (error v M Z A e n q) (C*q.t^(n+2)) := by
  obtain ⟨X,hX,he⟩ := effective (D := D) hv hZ H n
  obtain ⟨C,hC,h⟩ := hX.bound 2
  refine ⟨C,hC,fun q M hρ z x => ?_⟩
  rw [he q M hρ,q.mode_norm]
  simp only [Pi.smul_apply,smul_eq_mul,norm_mul,norm_pow,
    Complex.norm_real,Real.norm_of_nonneg q.t_pos.le]
  rw [mul_left_comm,mul_comm C]
  exact mul_le_mul_of_nonneg_left (h _ _ _) (pow_nonneg q.t_pos.le _)

end Corner.ShapeTrial
