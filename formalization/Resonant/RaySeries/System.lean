module
public import Resonant.TransportFlow.Normalize

@[expose] public noncomputable section
namespace Corner.RaySeries
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Envelope Falloff
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {F G U V : ℝ → Line} {f g w u : Wave} {v : Normal} {M : Cylinder}
  {i j n m : ℕ} {k h a t z x b C : ℝ} {l : ℤ} {D B : ℝ → Wave}
  {d : ℝ → ℂ} {α β : ℂ} {r : Line}
open Harmonics Ripple TransportFlow Finset
abbrev Powers := ℕ → ℝ → Wave → Wave
abbrev Terms := ℕ → ℝ → Wave
abbrev Shifts := ℕ → ℝ → ℂ
variable {P : Powers} {A : Terms} {e : Shifts} {q : Window v M}


def reduced (P : Powers) (e : Shifts) (i : ℕ) (k : ℝ) (f : Wave) :=
  P i k f - e i k • f

lemma reduced_op (hp : Operator (P i)) (he : Scalar (e i)) : Operator (reduced P e i) := by
  refine ⟨fun hf hg k => ?_,fun hf k α => ?_,fun ha => (hp.apply ha).sub (.scale he ha)⟩
  · simp only [reduced,hp.add hf hg,smul_add]
    abel
  simp only [reduced,hp.scale hf,smul_sub]
  rw [smul_comm α]

def cross (A : Terms) (n : ℕ) : ℝ → ℂ :=
  ∑ i ∈ range n, fun k => bracket (A (i+1) k) (A (n-i) k)

def target (A : Terms) (n : ℕ) (k : ℝ) : ℂ := -((cross A n k).re:ℂ)/2

lemma regular_target (ha : ∀ n, Amplitude (A n)) (n : ℕ) :
    Scalar (target A n) := by
  have hs : Scalar (cross A n) := Scalar.sum _ fun i _ => (ha _).pair (ha _)
  exact fun k hk => (hs.real.neg k hk).div_const _

structure System (v : Normal) (M : Cylinder) (P : Powers) (D : ℝ → Wave) : Prop where
  calibrated : Calibrated v
  model : ModelSmooth M
  lead : Initial v M (P 0) D
  ops : ∀ i, Operator (P i)

structure Series (v : Normal) (M : Cylinder) (P : Powers) (A : Terms) (e : Shifts) : Prop where
  amp : ∀ n, Amplitude (A n)
  energy : ∀ n, Scalar (e n)
  ground : A 0 = fun _ => Ripple.ground v
  first : e 0 = 0
  phase : ∀ n k, bracket (Ripple.ground v) (A (n+1) k) = target A n k
  equation : ∀ n, ∀ q : Window v M, q.t = 1 →
    radial v (A (n+1) q.k) + ∑ i ∈ range (n+1), reduced P e i q.k (A (n-i) q.k) = 0


end Corner.RaySeries
