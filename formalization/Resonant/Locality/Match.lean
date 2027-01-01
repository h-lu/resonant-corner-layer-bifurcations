module
public import Resonant.Locality.Drift

@[expose] public noncomputable section
namespace Corner.Locality
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open MeasureTheory TopologicalSpace Physical Outside Zoom
open scoped RealInnerProductSpace
variable {N : ℕ} {d e : Data N} {x y z : E N} {D Ω : Set (E N)} {U V : Family N}
  {v : Normal} {u w f g : Field N} {A B : Coeff N} {i j k n : ℕ} {a b c h r s t : ℝ}
  {ι : Type} {l : Filter ι}

open Virial

namespace Linked
variable (p : Linked v d e D U V)
include p

lemma cancel (hv : Calibrated v) (hA : Expansion v d D U A) (hB : Expansion v e D V B)
    (hy : y ∈ D) (k : ℕ) (h s : ℝ) :
    Z d U h (d.atR y (h*s)) - Z e V h (d.atR y (h*s)) =
      jetError d U A k h y s - jetError e V B k h y s := by
  have he : (∑ j ∈ Finset.range (k+1), h^j * A j y s) =
      ∑ j ∈ Finset.range (k+1), h^j * B j y s :=
    Finset.sum_congr rfl fun j _ => by rw [p.coefficients hv hA hB j _ hy]
  rw [jetError,jetError,he,p.atR hy,sub_sub_sub_cancel_right]

lemma drift (hv : Calibrated v) (hA : Expansion v d D U A) (hB : Expansion v e D V B)
    (hu : Virial.Regular d U h) (hw : Virial.Regular e V h)
    (hy : y ∈ D) (hx : d.atR y (h*s) ∈ d.closed) (hx' : d.atR y (h*s) ∈ e.closed)
    (k : ℕ) :
    Virial.drift d U h (d.atR y (h*s)) - Virial.drift e V h (d.atR y (h*s)) =
      adjusted d U A k h y s - adjusted e V B k h y s := by
  have h₁ := jet_track hA hu (p.label.1 hy) hx k
  have h₂ := jet_track hB hw (p.label'.1 hy) (p.atR hy _ ▸ hx') k
  let x := d.atR y (h*s)
  have ht : HasDerivAt (fun t => h*Real.exp t) h 0 := by
    simpa using (Real.hasDerivAt_exp 0).const_mul h
  have h₃ := Crossing.changeH_deriv ((hu x hx).differentiableAt one_ne_zero)
  have h₄ := Crossing.changeH_deriv ((hw x hx').differentiableAt one_ne_zero)
  have ha : HasDerivAt (fun r => Z d U r x) (Crossing.changeH (Z d U) h x)
      (h*Real.exp 0) := by simpa using h₃
  have hb : HasDerivAt (fun r => Z e V r x) (Crossing.changeH (Z e V) h x)
      (h*Real.exp 0) := by simpa using h₄
  have he := ((ha.comp 0 ht).sub (hb.comp 0 ht)).congr_of_eventuallyEq
    (f₁ := tracked s (jet d U A k h y) - tracked s (jet e V B k h y)) (by
      apply Eventually.of_forall
      intro t
      have hb := p.cancel hv hA hB hy k (h*Real.exp t) (s*Real.exp (-t))
      rw [show h*Real.exp t * (s*Real.exp (-t)) = h*s by
        rw [Real.exp_neg]; field_simp] at hb
      exact hb.symm)
  rw [drift_eq hu hx,drift_eq hw hx',mul_comm h (Crossing.changeH (Z d U) h _),
    mul_comm h (Crossing.changeH (Z e V) h _)]
  exact he.unique (h₁.sub h₂)
end Linked
end Corner.Locality
