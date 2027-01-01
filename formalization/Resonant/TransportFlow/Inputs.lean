module
public import Resonant.Harmonics.Decay
public import Resonant.Ripple.Mixed

@[expose] public noncomputable section
namespace Corner.TransportFlow
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Envelope Falloff
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {F G U V : ℝ → Line} {f g w u : Wave} {v : Normal} {M : Cylinder}
  {i j n m : ℕ} {k h a t z x b C : ℝ} {l : ℤ} {A B D : ℝ → Wave}
  {d e : ℝ → ℂ} {α β : ℂ} {r : Line}
open Harmonics Ripple
variable {P Q : ℝ → Wave → Wave} {q : Window v M} {W T : ℝ → Wave}


/-- The normal transport coefficient at the endpoint of the form path. -/
def factor (M : Cylinder) (k : ℝ) : ℂ := 2*Complex.I*M.ρ*momentum k

lemma nonzero (hm : ModelSmooth M) (k : ℝ) : factor M k ≠ 0 := by
  have hp := Harmonics.positive k
  unfold factor
  simp [hp.ne',hm.1.ne',Complex.I_ne_zero]

lemma coefficient (M : Cylinder) : Scalar (factor M) :=
  (Scalar.const _).mul Harmonics.regular

lemma ground_norm (hv : Calibrated v) : bracket (Ripple.ground v) (Ripple.ground v) = 1 := by
  rw [show Ripple.ground v = tensor v.φ (fun _ => 1) by
    funext z x; simp [Ripple.ground,row,toWave,tensor,axial,angular]]
  rw [Ripple.normalize hv,Carrier.self (F := fun _ => 1) (by simp)]
  simp [avg,Meridian.positive.ne']

structure Operator (P : ℝ → Wave → Wave) : Prop where
  add : ∀ {f g : Wave}, rapidWave f → rapidWave g → ∀ k, P k (f+g) = P k f + P k g
  scale : ∀ {f : Wave}, rapidWave f → ∀ k (α : ℂ), P k (α • f) = α • P k f
  apply : ∀ {A}, Amplitude A → Amplitude (fun k => P k (A k))

structure Initial (v : Normal) (M : Cylinder) (P : ℝ → Wave → Wave)
    (D : ℝ → Wave) : Prop extends Operator P where
  seed : Amplitude D
  cancel : ∀ q : Window v M, q.t = 1 →
    radial v (D q.k) + P q.k (Ripple.ground v) = 0
  shift : ∀ r, Envelope.Smooth r → ∀ q : Window v M, q.t = 1 →
    P q.k (Ripple.ground v * Amplitude.color r) =
      P q.k (Ripple.ground v) * Amplitude.color r -
        factor M q.k • (Ripple.ground v * Amplitude.color (deriv r))

structure Solves (v : Normal) (M : Cylinder) (P : ℝ → Wave → Wave)
    (A T W : ℝ → Wave) (d : ℝ → ℂ) : Prop where
  along : Amplitude T
  next : Amplitude W
  energy : Scalar d
  free : ∀ k, radial v (T k) = 0
  equation : ∀ q : Window v M, q.t = 1 →
    radial v (W q.k) + P q.k (T q.k) - d q.k • Ripple.ground v = A q.k


end Corner.TransportFlow
