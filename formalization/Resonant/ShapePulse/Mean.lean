module
public import Resonant.ShapePulse.Gradient
public import Resonant.Envelope.Phase

@[expose] public noncomputable section
namespace Corner.ShapePulse
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open NormalODE ShapeODE
variable {v : Normal} {P : Revolution} {K I : Set ℝ}
  {a b h t x z r s c C ρ ε δ σ D : ℝ} {l k m n j i : ℕ} {p q : Plane}
  {F G U V : Profile} {f g : Line} {X Y : ℝ → Line} {m₀ m₁ : ℤ}

lemma Light.estimate (hf : Light I F) (ho : IsOpen I) (hk : K ⊆ I) (hc : IsCompact K)
    (i : ℕ) (hb : 0 < b) : ∃ C > 0, ∀ ρ ∈ K, ∀ z x,
      ‖iteratedFDeriv ℝ i (joint F) (ρ,z,x)‖ ≤ C * Real.exp (-(b*|z|)) := by
  induction i generalizing F with
  | zero =>
    obtain ⟨C,hC,h⟩ := hf.fast K hk hc b hb
    exact ⟨C,hC,fun ρ hr z x => by rw [norm_iteratedFDeriv_zero]; exact h ρ hr x z⟩
  | succ i ih =>
    obtain ⟨A,hA,h₁⟩ := ih (hf.shape ho)
    obtain ⟨B,hB,h₂⟩ := ih (hf.normal ho)
    obtain ⟨C,hC,h₃⟩ := ih (hf.angle ho)
    let D := ‖one‖*A + ‖two‖*B + ‖three‖*C
    refine ⟨D+1,by unfold D; positivity,fun ρ hr z x => ?_⟩
    refine (split_bound (hf.sym 0) ho (hk hr) x z i).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one :
      D ≤ D+1) (by positivity))
    unfold D
    rw [add_mul,add_mul,mul_assoc,mul_assoc,mul_assoc]
    exact add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (h₁ ρ hr z x) (norm_nonneg one))
      (mul_le_mul_of_nonneg_left (h₂ ρ hr z x) (norm_nonneg two)))
      (mul_le_mul_of_nonneg_left (h₃ ρ hr z x) (norm_nonneg three))

lemma mean (ho : IsOpen I) (hf : SmoothPeriodic I X) (hr : ρ ∈ I) :
    ContDiffAt ℝ ∞ (fun t => avg (X t)) ρ :=
  ((ShapeAngle.integral ho hf hr period).comp (f := fun t => (t,period)) ρ
    (contDiffAt_id.prodMk contDiffAt_const)).div_const period

lemma smooth (hf : SmoothPeriodic I X) (hr : ρ ∈ I) : Envelope.Smooth (X ρ) :=
  ⟨ShapeAngle.slice hf hr,(hf ρ hr).1⟩

lemma primitive (ho : IsOpen I) (hf : SmoothPeriodic I X) :
    SmoothPeriodic I (fun t => Envelope.primitive (X t)) := by
  intro ρ hr
  refine ⟨(Envelope.primitive_reg (smooth hf hr)).2,fun x => ?_⟩
  exact (contDiffAt_snd.mul ((mean ho hf hr).comp (ρ,x) contDiffAt_fst)).sub
    (ShapeAngle.integral ho hf hr x)

end Corner.ShapePulse
