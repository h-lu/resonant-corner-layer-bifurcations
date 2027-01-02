module
public import Resonant.Carrier.Bundle

@[expose] public noncomputable section
namespace Corner.Carrier
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Meridian
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g w : Wave} {a b x y h c r t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
variable {S : Scale} {P : Strip.Bound S M h} {u : Wave} {l k : ℕ}
open Centers Quartic
variable {σ τ : Bool}
variable {p q : ℝ} {s : ℂ}
variable {e d ξ ζ : Wave} {α β γ μ : ℂ}
variable {R : ℝ} {z : ℝ}
open Asymptotics Trial FlatForm
variable {F G Y U V : Line} {a₀ a₁ a₂ a₃ : ℝ → ℂ}


structure Aligned (v : Normal) (M : Cylinder) (h t b B : ℝ) : Prop where
  pos : 0 < h
  unit : h ≤ 1
  bound : h*|b| ≤ B
  matchK : |(h*M.ρ*b)^2 - t*v.a| ≤ B*h

lemma Aligned.neg (ha : Aligned v M h t b B) : Aligned v M h t (-b) B :=
  ⟨ha.pos,ha.unit,by rw [abs_neg]; exact ha.bound,by rw [mul_neg,neg_sq]; exact ha.matchK⟩

lemma Aligned.zero (ha : Aligned v M h t b B) : Aligned v M h 0 0 B := by
  have hp := ha.pos
  have hb := (mul_nonneg hp.le (abs_nonneg _)).trans ha.bound
  refine ⟨ha.pos,ha.unit,by simpa using hb,?_⟩
  simpa using mul_nonneg hb hp.le

lemma angular_norm (hr : Radial U) (ha : Tone b A a₀) (hh : 0 ≤ h)
    (hh' : h ≤ 1) (hb : h*|b| ≤ B) :
    h*waveNorm (dx (tensor U a₀)) ≤ (1+B)*A*waveNorm (axial U) := by
  rw [tensor_x U ha.circ]
  rcases hh.eq_or_lt with h0|hp
  · subst h
    simp only [zero_mul] at hb ⊢
    exact mul_nonneg (mul_nonneg (by positivity) ha.nonneg) (wave_nonneg _)
  rw [← mul_div_cancel₀ ((1+B)*A) hp.ne',mul_assoc]
  exact mul_le_mul_of_nonneg_left (tensor_bound hr ha.circ.first fun x =>
    (le_div_iff₀' hp).mpr (ha.grad hh hh' hb x)) hh

theorem Response.approx (hv : Calibrated v) (hr : Response v t p U)
    (M : Cylinder) (A B : ℝ) :
    ∃ D : ℝ, ∀ {h b a₀}, Aligned v M h t b B → Tone b A a₀ →
      Approx v M h D (tensor (forcingLine v) a₀) (tensor U a₀) := by
  let X := A * waveNorm (axial (forcingLine v))
  let Y := A * waveNorm (axial U) + A * waveNorm (axial (deriv U)) +
    (1+B)*A*waveNorm (axial U)
  let Z := (B+M.ρ^2*(1+2*B))*A*waveNorm (axial U)
  refine ⟨max (max X Y) Z,?_⟩
  intro h b a₀ ha hb
  have hf := source_rapid hv
  have hg := error_ok v M h t hb.circ
  have hu := hr.radial
  refine ⟨tensor_ok hf hb.circ,tensor_ok hu hb.circ,
    (tensor_bound hf hb.circ hb.amp).trans ((le_max_left X Y).trans (le_max_left _ _)),?_,
    _,tensor_ok hu hg,?_,equation hu hb.circ hr.solves M h⟩
  · rw [size,tensor_z (hu.reg.differentiable (by simp))]
    exact (add_le_add (add_le_add (tensor_bound hu hb.circ hb.amp)
      (tensor_bound hu.first hb.circ hb.amp))
      (angular_norm hu hb ha.pos.le ha.unit ha.bound)).trans
        ((le_max_right X Y).trans (le_max_left _ _))
  exact (tensor_bound hu hg (hb.err ha.pos.le ha.unit ha.bound ha.matchK)).trans
    ((mul_right_comm _ _ _).trans_le (mul_le_mul_of_nonneg_right (le_max_right _ Z) ha.pos.le))


end Corner.Carrier
