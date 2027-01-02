module
public import Resonant.Peel.Symbol

@[expose] public noncomputable section
namespace Corner.Peel
open Set Filter Topology Metric MeasureTheory TopologicalSpace Strip Band Shear Asymptotics
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {F G : Strip.Field} {f g a : Line} {v : Normal} {M : Cylinder} {S : Meridian.Scale}
  {k j i n m : ℕ} {r h s t z x y b C : ℝ} {u w e d : Point → ℝ}
  {I J : Axis} {p : Plane} {q : Point} {A : ℕ → Strip.Field} {l : ℤ}
  {d₁ : Data 2} {D : Set (Corner.E 2)} {U : Family 2}
open Envelope


def sample (A : ℕ → Strip.Field) (n : ℕ) (q : Point) :=
  ∑ i ∈ Finset.range n, q.h^i * A i q.p

def quotient (u : Point → ℝ) (F : Strip.Field) (q : Point) := (u q - F q.p) / q.h

structure Source (u : Point → ℝ) (A : ℕ → Strip.Field) : Prop where
  reg : ∀ n, Symbol (A n)
  rem : ∀ n, ∃ e, Shear.Poly e ∧ ∀ᶠ q in Band.limit, u q = sample A n q + q.h^n * e q

lemma sample_tail (A : ℕ → Strip.Field) (n : ℕ) (q : Point) :
    sample A (n+1) q = A 0 q.p + q.h * sample (fun i => A (i+1)) n q := by
  simp only [sample,Finset.sum_range_succ',pow_zero,one_mul,Finset.mul_sum,pow_succ']
  simp only [mul_assoc,add_comm]

lemma Source.tail (H : Source u A) :
    Source (quotient u (A 0)) (fun i => A (i+1)) := by
  refine ⟨fun _ => H.reg _,fun n => ?_⟩
  obtain ⟨e,he,h⟩ := H.rem (n+1)
  refine ⟨e,he,?_⟩
  filter_upwards [h,Band.pos] with q hq hp
  rw [quotient,hq,sample_tail,pow_succ,div_eq_iff hp.ne']
  ring

lemma Source.poly (H : Source u A) : Shear.Poly u := by
  obtain ⟨e,he,h⟩ := H.rem 0
  exact FormSpeed.poly_eq he (by simpa [sample,EventuallyEq] using h.mono (fun _ ha => ha.symm))

inductive Jet : (Point → ℝ) → Prop where
  | fixed {F : Strip.Field} (hf : Symbol F) : Jet (fun q => F q.p)
  | time : Jet Point.h
  | slide {F : Strip.Field} (hf : Band.Smooth F) : Jet (fun q => F (Band.loc q))
  | series {u : Point → ℝ} {A : ℕ → Strip.Field} (H : Source u A) : Jet u
  | add {u w : Point → ℝ} (hu : Jet u) (hw : Jet w) : Jet (fun q => u q + w q)
  | mul {u w : Point → ℝ} (hu : Jet u) (hw : Jet w) : Jet (fun q => u q * w q)
  | congr {u w : Point → ℝ} (hu : Jet u) (he : ∀ᶠ q in Band.limit, w q = u q) : Jet w


end Corner.Peel
