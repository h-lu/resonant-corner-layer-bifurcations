module
public import Resonant.ShapeTrial.Truncate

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

lemma reduced_ops (hp : ∀ i, Acts I (W i)) (H : ShapeFlow.Series v I W A e) (i : ℕ) :
    ShapeFlow.Operator I (reduced W e i) := by
  cases i with
  | zero => exact ((hp 0).times (reg I)).op
  | succ i =>
    have hr := ((hp (i+1)).times (mom_power I i)).minus
      ((Acts.identity I).times (H.energy (i+1)))
    exact ((hr.times (reg I)).times (reg I)).op

theorem residual (hv : Calibrated v) (hp : ∀ i, Acts I (W i))
    (H : ShapeFlow.Series v I W A e) (q : Window D) (n : ℕ) :
    radial v (partialWave A (n+1) q) +
      (q.t:ℂ) • applied (reduced W e) (n+1) q (partialWave A (n+1) q) =
      (q.t:ℂ)^(n+1) • leftover (reduced W e) A n q := by
  rw [apply_eval (reduced_ops hp H) H.amp,partialWave,
    (Truncated.radial_linear v).eval (F := fun i => A i q.p) (fun i => (H.amp i).rapid q.hp),
    smul_add,← add_assoc,Triangular.cancel,leftover,smul_add,smul_comm (q.t:ℂ)]
  · rw [H.ground,radial_ground hv]
  exact fun i => H.equation i q.p q.hp

def power (W : Powers) (n : ℕ) (q : Window D) (f : Wave) :=
  Triangular.eval n (q.h:ℂ) (fun i => W i q.p f)

def correction (e : Energy) (n : ℕ) (q : Window D) :=
  (q.h:ℂ)^2 * Triangular.eval n (q.t:ℂ) (fun i => e (i+1) q.p)

lemma decrease (W : Powers) (e : Energy) (i : ℕ) (q : Window D) (f : Wave) :
    (q.t:ℂ)^(i+2) • reduced W e (i+1) q.p f =
      (q.h:ℂ)^(i+2) • W (i+1) q.p f -
      ((q.h:ℂ)^2 * ((q.t:ℂ)^i * e (i+1) q.p)) • f := by
  rw [reduced_eq,smul_sub,smul_smul,smul_smul,smul_smul,← mul_pow,q.time_c]
  rw [show (q.t:ℂ)^(i+2) * mom q.p^2 * e (i+1) q.p =
    (q.h:ℂ)^2 * ((q.t:ℂ)^i * e (i+1) q.p) by rw [← q.time_c,pow_add]; ring]

lemma reduce (W : Powers) (e : Energy) (n : ℕ) (q : Window D) (f : Wave) :
    (q.t:ℂ) • applied (reduced W e) (n+1) q f =
      (q.h:ℂ) • power W (n+1) q f - correction e n q • f := by
  simp only [applied,power,correction,Triangular.eval,Finset.sum_range_succ',pow_zero,
    one_smul,smul_add,Finset.smul_sum,Finset.mul_sum,Finset.sum_smul]
  simp only [smul_eq_mul,smul_smul,← pow_succ',decrease,Finset.sum_sub_distrib]
  rw [reduced,smul_smul,q.time_c]
  abel

end Corner.ShapeTrial
