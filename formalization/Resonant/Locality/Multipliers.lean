module
public import Resonant.Locality.Bridge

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

lemma outer_z (B : Base N) (hT : T ⊆ B.d.closed) (hw : Weights B.d U) (R : Regime ι) :
    Cost (onSet R T) false (eval (Z B.d U ∘ R.h)) ∧
    Cost (onSet R T) false (eval (Virial.drift B.d U ∘ R.h)) := by
  obtain ⟨_,_,C,hC,h⟩ := hw
  let A := fun i => C*(1+‖gap B‖ * (R.h i)⁻¹)
  have hc : Cost R false A :=
    ((Cost.const R 1).add ((Cost.const R ‖gap B‖).mul (Isolate.inv R))).mul_left (Cost.const R C)
  have hf := pull (S := onSet R T) hc (on_fst R T) (fun _ => rfl)
  have he : ∀ᶠ p in (onSet R T).l, |eval (Z B.d U ∘ R.h) p| +
      |eval (Virial.drift B.d U ∘ R.h) p| ≤ ‖A p.1‖ := by
    filter_upwards [on_mem R T,(on_fst R T).eventually (R.down.eventually h),
      (on_fst R T).eventually R.pos] with p hp hi hh
    refine (hi p.2 (hT hp)).2.trans ?_
    unfold A
    rw [weight,div_eq_mul_inv,Real.norm_eq_abs]
    refine le_trans ?_ (le_abs_self _)
    have hx : |B.d.q p.2| ≤ ‖gap B‖ := (gap B).norm_coe_le_norm ⟨_,hT hp⟩
    gcongr
  exact ⟨Cost.of_le hf (he.mono fun _ hi => (le_add_of_nonneg_right (abs_nonneg _)).trans hi),
    Cost.of_le hf (he.mono fun _ hi => (le_add_of_nonneg_left (abs_nonneg _)).trans hi)⟩

namespace Site
variable (P : Site v B D U F S a) (hS : Along R S)
include P hS

lemma z_diff (hT : T ⊆ B.d.closed) : Cost (onSet R T) true
    (fun p => eval (Z B.d F ∘ R.h) p - eval (Z B.d U ∘ R.h) p) :=
  fun K => on_iff.mpr ((P.zclose hS K).mono fun _ hi _ hx => hi _ (hT hx))

lemma z_cost (hT : T ⊆ B.d.closed) : Cost (onSet R T) false (eval (Z B.d F ∘ R.h)) := by
  simpa only [sub_add_cancel] using (P.z_diff hS hT).bounded.add
    (outer_z B hT P.ref.2.2.1 R).1

end Site

lemma local_product (h : Cost (onSet R T) false (eval Y)) (g : Cost (onSet R T) false (eval W))
    {K : ι → Set (E N)} (h₁ : FlatOnSet R (fun i => T ∩ K i) Y)
    (h₂ : FlatOnSet R (fun i => T \ K i) W) :
    Cost (onSet R T) true (fun p => eval Y p * eval W p) := by
  intro L
  obtain ⟨m,hm⟩ := times_power h L
  obtain ⟨n,hn⟩ := times_power g L
  apply on_iff.mpr
  filter_upwards [on_iff.mp hm,on_iff.mp hn,h₁ n,h₂ m] with i hi hj he hh x hx
  simp only [eval,Real.norm_eq_abs,abs_mul]
  by_cases hk : x ∈ K i
  · have ha := he _ ⟨hx,hk⟩
    rw [Real.rpow_natCast] at ha
    exact (mul_le_mul_of_nonneg_right ha (abs_nonneg _)).trans (hj _ hx)
  have hb := hh _ ⟨hx,hk⟩
  rw [Real.rpow_natCast] at hb
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right hb (abs_nonneg _)).trans (hi _ hx)

end Corner.Locality
