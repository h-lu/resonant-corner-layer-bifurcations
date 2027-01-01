module
public import Resonant.Envelope.Moment

@[expose] public noncomputable section
namespace Corner.Envelope
open Set Filter Topology Metric MeasureTheory TopologicalSpace NormalODE
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {F G U V : ℝ → Line} {f g u a : Line} {v : Normal} {M : Cylinder}
  {k j i n m : ℕ} {r h s t z x y b C : ℝ} {l q : ℤ}


def remainder (v : Normal) (F : ℝ → Line) : ℝ → Line :=
  fun x z => F x z - moment F (row v.φ) x * v.φ z

lemma decay (hv : Calibrated v) (hf : Pulse F) : Pulse (remainder v F) :=
  hf.sub ((base hv).scale (hf.moment (base hv)))

lemma perp (hv : Calibrated v) (hf : Pulse F) (x : ℝ) :
    OrthogonalLine v.φ (remainder v F x) := by
  have he : Integrable (fun z => F x z * v.φ z) := hf.pair (base hv) x
  have hb := hv.mode.2.1.const_mul (moment F (row v.φ) x)
  have hp : (fun z => remainder v F x z * v.φ z) =
      (fun z => F x z * v.φ z - moment F (row v.φ) x * v.φ z^2) := by
    funext z
    rw [remainder,sub_mul,mul_assoc,sq]
  refine ⟨(decay hv hf).pair (base hv) x,?_⟩
  rw [hp,integral_sub he hb,integral_const_mul,hv.mode.2.2.1,mul_one]
  exact sub_self _

def Response (v : Normal) (F U : ℝ → Line) :=
  Pulse U ∧ ∀ x, ShiftedSolve v.lower (F x) (U x) v.a ∧ OrthogonalLine v.φ (U x)

lemma solve (hv : Calibrated v) (hf : Pulse F) (ho : ∀ x, OrthogonalLine v.φ (F x)) :
    ∃ U, Response v F U := by
  obtain ⟨U,hU,he⟩ := ground hv isOpen_univ hf.1 (fun x _ => ho x)
  refine ⟨U,⟨hU,fun x => ?_⟩,fun x => (he x trivial).1⟩
  apply (he x trivial).2
  have hh := (he (x+period) trivial).1
  dsimp only at hh
  rw [hf.2 x] at hh
  exact hh

lemma Response.eq (H : Response v F U) (x z : ℝ) :
    -iteratedDeriv 2 (U x) z + 2*v.lower z * U x z + v.a * U x z = F x z :=
  (H.2 x).1.2.2 z

lemma projected (hv : Calibrated v) (hf : Pulse F) : ∃ U, Response v (remainder v F) U :=
  solve hv (decay hv hf) (perp hv hf)

lemma odd (hv : Calibrated v) (hf : Pulse F) (ho : ∀ x, Function.Odd (F x)) :
    ∀ x, OrthogonalLine v.φ (F x) := by
  intro x
  refine ⟨hf.pair (base hv) x,?_⟩
  have he := MeasureTheory.integral_neg_eq_self (fun z => F x z * v.φ z) volume
  simp only [ho x _,hv.even _,neg_mul,integral_neg] at he
  linarith only [he]


end Corner.Envelope
