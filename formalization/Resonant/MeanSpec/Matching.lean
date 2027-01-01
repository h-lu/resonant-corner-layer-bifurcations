module
public import Resonant.MeanSpec.Bridge

@[expose] public noncomputable section
namespace Corner.MeanSpec
open Set Filter Topology Metric MeasureTheory TopologicalSpace Physical Outside
open Nonlinear Folds Reduce Away Locality MeanZoom
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 440000
variable {N : ℕ} {d : Data N} {B : Base N} {x y z : E N}
  {D Ω T : Set (E N)} {S : Set (Field N)} {U V : Family N}
  {v : Normal} {u w f g φ ψ p q : Field N} {i j k n : ℕ} {a b c h r s t L K : ℝ}
  {ι : Type} {R : Regime ι} {α β : ι → ℝ} {Y W F G P Q : ι → Field N}
  {Λ : Refs N} {A : Corner.Jets N} {δ : Line} {I : ι → ℕ}
variable (H : Bridge R v B S D Λ a δ P Q F G) (M : Wave R v B S D Λ a δ P F α Y)
include H M
lemma Bridge.core (hT : T ⊆ B.d.closed) :
    Cost (onSet R T) true (fun p =>
      (eval (refZ R B D Λ P) p - eval (refZ R B D Λ Q) p) * eval Y p) ∧
    Cost (onSet R T) true (fun p =>
      (eval (drift R B D Λ P) p - eval (drift R B D Λ Q) p) * eval Y p) := by
  let K := fun i => coreTube B.d D (R.h i)
  have hh := H.left.ref_cost hT
  have hh' := H.right.ref_cost hT
  have ht : FlatOnSet R (fun i => T \ K i) Y := fun k =>
    (M.tail k).mono fun _ hi _ hx => hi _ ⟨hT hx.1,hx.2⟩
  have hc := point_cost hT M.read M.cost
  have he (k : ℝ) : ∀ᶠ i in R.l, ∀ x ∈ T ∩ K i,
      |refZ R B D Λ P i x - refZ R B D Λ Q i x| ≤ R.h i^k ∧
      |drift R B D Λ P i x - drift R B D Λ Q i x| ≤ R.h i^k := by
    obtain ⟨n,hn⟩ := exists_nat_gt k
    filter_upwards [R.scale,R.down.eventually (core_estimate H.left.setup.toSheet
      H.left.setup.normal n),H.left.picks,H.right.picks,H.common] with i hi hu hp hq he x hx
    have hm := Real.rpow_le_rpow_of_exponent_ge hi.1 hi.2 hn.le
    rw [Real.rpow_natCast] at hm
    have hl := hu _ hp _ hq he _ hx.2 (hT hx.1)
    exact ⟨hl.1.trans hm,hl.2.trans hm⟩
  refine ⟨local_product (Y := fun i => refZ R B D Λ P i - refZ R B D Λ Q i)
    (hh.1.sub hh'.1) hc (fun k => (he k).mono fun _ hi _ hx => (hi _ hx).1) ht,
    local_product (Y := fun i => drift R B D Λ P i - drift R B D Λ Q i)
    (hh.2.sub hh'.2) hc (fun k => (he k).mono fun _ hi _ hx => (hi _ hx).2) ht⟩

lemma Bridge.z_match (hT : T ⊆ B.d.closed) :
    Cost (onSet R T) true (fun p =>
      (eval (potF R B P F) p - eval (potF R B Q G) p) * eval Y p) := by
  have he := ((H.left.z_diff hT).sub (H.right.z_diff hT)).mul
    (point_cost hT M.read M.cost)
  refine (he.add (H.core M hT).1).congr ?_
  exact Eventually.of_forall fun p => by ring



end Corner.MeanSpec
