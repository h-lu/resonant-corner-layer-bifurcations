module
public import Resonant.Locality.Multipliers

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


open RankOne

namespace Bridge
variable (L : Bridge v B B' D U V F G S a) (M : Wave R v B D U F S a α Y)
include L M

lemma core (hT : T ⊆ B.d.closed) (hT' : T ⊆ B'.d.closed) :
    Cost (onSet R T) true (fun p =>
      (eval (Z B.d U ∘ R.h) p - eval (Z B'.d V ∘ R.h) p) * eval Y p) ∧
    Cost (onSet R T) true (fun p =>
      (eval (Virial.drift B.d U ∘ R.h) p - eval (Virial.drift B'.d V ∘ R.h) p) * eval Y p) := by
  let K := fun i => coreTube B.d D (R.h i)
  have hh := outer_z B hT L.left.ref.2.2.1 R
  have hh' := outer_z B' hT' L.right.ref.2.2.1 R
  have ht : FlatOnSet R (fun i => T \ K i) Y := fun k =>
    (M.tail k).mono fun _ hi _ hx => hi _ ⟨hT hx.1,hx.2⟩
  have hc := point_cost hT M.read M.cost
  have he (k : ℝ) : ∀ᶠ i in R.l, ∀ x ∈ T ∩ K i,
      |Z B.d U (R.h i) x - Z B'.d V (R.h i) x| ≤ R.h i^k ∧
      |Virial.drift B.d U (R.h i) x - Virial.drift B'.d V (R.h i) x| ≤ R.h i^k := by
    obtain ⟨n,hn⟩ := exists_nat_gt k
    filter_upwards [R.scale,R.down.eventually (L.link.coreTube L.calibrated n)] with i hi hu x hx
    have hm := Real.rpow_le_rpow_of_exponent_ge hi.1 hi.2 hn.le
    rw [Real.rpow_natCast] at hm
    have hl := hu _ hx.2 (hT hx.1) (hT' hx.1)
    exact ⟨hl.1.trans hm,hl.2.trans hm⟩
  refine ⟨local_product (Y := fun i => Z B.d U (R.h i) - Z B'.d V (R.h i))
    (hh.1.sub hh'.1) hc (fun k => (he k).mono fun _ hi _ hx => (hi _ hx).1) ht,
    local_product (Y := fun i => Virial.drift B.d U (R.h i) - Virial.drift B'.d V (R.h i))
    (hh.2.sub hh'.2) hc (fun k => (he k).mono fun _ hi _ hx => (hi _ hx).2) ht⟩

lemma z_match (hT : T ⊆ B.d.closed) (hT' : T ⊆ B'.d.closed) :
    Cost (onSet R T) true (fun p =>
      (eval (Z B.d F ∘ R.h) p - eval (Z B'.d G ∘ R.h) p) * eval Y p) := by
  have he := ((L.left.z_diff M.along hT).sub (L.right.z_diff M.along hT')).mul
    (point_cost hT M.read M.cost)
  refine (he.add (L.core M hT hT').1).congr ?_
  exact Eventually.of_forall fun p => by ring

end Bridge

end Corner.Locality
