module
public import Resonant.FibreGauge.Operator
public import Corner.Cluster

@[expose] public noncomputable section
namespace Corner.FibreGauge
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open PairAxes (Axes)
variable {k j n m : ℕ} {x y z : E (k+1+j)} {a b c : E (k+1)} {e w : E (j+1)}
  {p q : Field (k+1)} {d : Data (k+1)} 
  {r s t h R : ℝ} {v : Normal}
open Physical (standard)
open Rotation (weighted heightL heightL_apply tau_smooth)
open Flatten (D)

def corrected (j : ℕ) (V : Family (k+1)) : Family (k+1) :=
  fun h a => V h a + h^3 * extra j a / 2

def embed (j : ℕ) (p : Field (k+1)) : Field (k+1+j) :=
  (fun a => gain j a * p a) ∘ quotient (k+1) j

variable {V : Family (k+1)} {β : Field (k+1)}

lemma potential (hh : h ≠ 0) (j : ℕ) :
    Z d (corrected j V) h a = Z d V h a + h^2 * extra j a := by
  unfold Z corrected
  field_simp
  ring

lemma linear (hh : h ≠ 0) (hx : 0 < tau (quotient (k+1) j x))
    (hp : ContDiffAt ℝ 2 p (quotient (k+1) j x)) :
    Tphys (rotated d j r) (fun t => V t ∘ quotient (k+1) j) (β ∘ quotient (k+1) j) h
      (embed j p) x = embed j (Tphys d (corrected j V) β h p) x := by
  unfold Tphys P Lin embed
  rw [Rotation.lap hx (((gain_smooth j hx).of_le (by simp)).mul hp),conjugate j hx hp]
  simp only [Function.comp_apply,corrected,rotated]
  field_simp
  ring

lemma square_term :
    (β ∘ quotient (k+1) j) x ^ 2 * embed j p x ^ 2 =
      embed j (fun a => β a ^ 2 * gain j a * p a ^ 2) x := by
  simp only [embed,Function.comp_apply]
  ring

lemma cross_term :
    (β ∘ quotient (k+1) j) x ^ 2 * embed j p x * embed j q x =
      embed j (fun a => β a ^ 2 * gain j a * p a * q a) x := by
  simp only [embed,Function.comp_apply]
  ring

end Corner.FibreGauge
