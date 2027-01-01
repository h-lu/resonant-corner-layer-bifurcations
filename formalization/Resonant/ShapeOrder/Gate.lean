module
public import Resonant.ShapeOrder.Parity
public import Resonant.FormSpeed.Cutoff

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

def gate : Family := fun q p => Curve.gate (p.1/Rlog q.2)
def pulse : Family := fun q p => q.2 * deriv (fun t => Curve.gate (p.1/Rlog t)) q.2

lemma even_gate (q p : Plane) : gate q (flip p) = gate q p := by
  rw [gate,gate,flip,neg_div,Curve.gate_spec.2.1]

lemma flat_x (hF : Size K n F) (he : ∀ q z x, F q (z,x) = F q (z,0)) (κ : Bool) :
    Along K κ n F := by
  apply Along.build hF (Size.zero K n)
  intro _
  filter_upwards with y
  rw [show (fun x => F y.1 (y.2.1,x)) = fun _ => F y.1 (y.2.1,0) by
    funext x; exact he ..]
  exact hasDerivAt_const _ _

lemma gate_size (K : Set ℝ) : Size K 0 gate := by
  refine ⟨0,1,one_pos,Eventually.of_forall fun y => ?_⟩
  simp only [gate,height,pow_zero,mul_one,abs_of_nonneg Curve.gate.nonneg]
  exact Curve.gate.le_one

lemma pulse_size (hf : TorusFamily P) (hk : K ⊆ P.I) : Size K 0 pulse := by
  rcases K.eq_empty_or_nonempty with rfl|⟨ρ,hρ⟩
  · refine ⟨0,1,one_pos,freq.mpr ?_⟩
    simp
  obtain ⟨k,he⟩ := FormSpeed.cutoff_poly (ShapeAngle.frame hf (hk hρ))
  obtain ⟨C,hC,hb⟩ := he.exists_pos
  refine ⟨k,C,hC,freq.mpr ?_⟩
  filter_upwards [Band.freq.mp hb.bound] with h ht r hr p hp
  rw [pow_zero,mul_one]
  have ha := ht p hp
  rw [Shear.norm_weight,Real.norm_eq_abs] at ha
  exact ha

lemma rated_gate (hf : TorusFamily P) (hk : K ⊆ P.I) (κ : Bool) :
    Rated K κ 0 gate := by
  apply Rated.build (flat_x (gate_size K) (fun _ _ _ => rfl) κ)
  rintro (_|_)
  · exact ⟨_,Along.zero K κ 0,Eventually.of_forall fun y => hasDerivAt_const _ (gate y.1 y.2)⟩
  refine ⟨_,flat_x (pulse_size hf hk) (fun _ _ _ => rfl) κ,?_⟩
  filter_upwards [pos K,(time K).eventually Strip.log_pos] with y hh hl
  let f := fun h => Curve.gate (y.2.1 / Rlog h)
  have hd : DifferentiableAt ℝ f y.1.2 :=
    (Curve.gate_spec.1.2.1.contDiffAt.comp (f := fun t => y.2.1 / Rlog t) y.1.2
      (contDiffAt_const.div (OpTime.log_smooth hh) hl.ne')).differentiableAt (by simp)
  have he := scale_deriv hd
  rw [RefBuild.log_one hd] at he
  exact he

end Corner.ShapeOrder
