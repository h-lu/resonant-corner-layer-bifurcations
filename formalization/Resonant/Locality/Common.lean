module
public import Resonant.Locality.Density

@[expose] public noncomputable section
namespace Corner.Locality
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open MeasureTheory TopologicalSpace Physical Outside Nonlinear Folds Reduce Away
open scoped RealInnerProductSpace
variable {N : ℕ} {d e : Data N} {B B' : Base N} {x y z : E N} {D Ω T : Set (E N)} {U V F G : Family N}
  {v : Normal} {u w f g φ ψ : Field N} {i j k n : ℕ} {a b c h r s t : ℝ}
  {ι : Type} {R : Regime ι} {S : Set ℝ} {α β : ι → ℝ} {Y W : ι → Field N} {p q : ι → X B}


lemma band_domain (hd : Geometry d) (hD : Label d D) (hr : r < d.r₀) :
    band d D r ⊆ d.Ω := (band_sub le_rfl).trans (strip_domain hd hD hr)

lemma Bridge.same_band (H : Bridge v B B' D U V F G S a) (b : ℝ) :
    band B.d D b = band B'.d D b := H.link.tube _

lemma Bridge.factor (H : Bridge v B B' D U V F G S a) (M : Wave R v B D U F S a α Y)
    (hT : T ⊆ B.d.closed) (hT' : T ⊆ B'.d.closed) :
    Cost (onSet R T) true (fun p =>
      (eval (Locality.factor B.d U ∘ R.h) p - eval (Locality.factor B'.d V ∘ R.h) p) * eval Y p) := by
  obtain ⟨h₁,h₂⟩ := H.core M hT hT'
  refine (h₂.sub (h₁.mul_left (Cost.const _ (2:ℝ)))).congr ?_
  exact Eventually.of_forall fun p => by simp only [eval,Function.comp_apply,Locality.factor]; ring

lemma signed_sq (h₁ : Cost (onSet R T) false (eval Y)) (h₂ : Cost (onSet R T) false (eval W))
    (he : FlatOnSet R (fun _ => T) (fun i => Y i - choice T Y W i • W i)) :
    Cost (onSet R T) true (fun p => (eval Y p)^2 - (eval W p)^2) := by
  have hs := RankOne.pull (S := onSet R T) (sign_cost R T Y W) (on_fst R T) (fun _ => rfl)
  have h := (flat_iff.mp he).mul (h₁.add (hs.mul h₂))
  refine h.congr ?_
  refine Eventually.of_forall fun p => ?_
  have ht : choice T Y W p.1 ^ 2 = 1 := by rw [← sq_abs,choice,sign_abs,one_pow]
  simp only [eval,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  rw [mul_comm (_-_) (_+_),← sq_sub_sq,mul_pow,ht,one_mul]

variable {L : ℝ} {I : ι → ℕ}
namespace Aligned
variable (H : Aligned R v B B' D U V F G S a L I α β Y W)
include H

lemma square (hf : SliceCut B.d D b c f) (hf' : SliceCut B'.d D b c f) :
    FlatOnSet R (fun _ => band B.d D b) (fun i =>
      Y i - choice (band B.d D b) Y W i • W i) := by
  intro K
  filter_upwards [H.agree hf hf' 0 K] with i hi x hx
  have h := hi.2.2.2.2.2 _ hx
  rwa [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at h

lemma density_match (hf : SliceCut B.d D b c f) (hf' : SliceCut B'.d D b c f) :
    FlatOnSet R (fun _ => band B.d D b) (fun i =>
      density B.d U (R.h i) (Y i) - density B'.d V (R.h i) (W i)) := by
  let T := band B.d D b
  have ht : T ⊆ B.d.closed :=
    (band_domain B.ok H.bridge.left.label (hf.lt.trans hf.stop)).trans subset_closure
  have ht' : T ⊆ B'.d.closed := by
    rw [show T = band B'.d D b from H.bridge.same_band b]
    exact (band_domain B'.ok H.bridge.right.label (hf'.lt.trans hf'.stop)).trans subset_closure
  have h₁ := point_cost ht H.left.read H.left.cost
  have h₂ := point_cost ht' H.right.read H.right.cost
  have hm := (H.bridge.factor H.left ht ht').mul h₁
  have he := (signed_sq h₁ h₂ (H.square hf hf')).mul_left
    (factor_cost B' ht' H.bridge.right.ref.2.2.1 R)
  apply flat_iff.mpr
  refine (hm.add he).congr ?_
  exact Eventually.of_forall fun _ => by simp only [eval,density,Function.comp_apply,Pi.sub_apply]; ring

end Aligned

end Corner.Locality
