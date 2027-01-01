module
public import Resonant.MeanSpec.Tail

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
variable (H : Trial R v B S D Λ a δ P F)
include H

open RankOne
lemma Trial.ref_cost (hT : T ⊆ B.d.closed) :
    Cost (onSet R T) false (eval (refZ R B D Λ P)) ∧
    Cost (onSet R T) false (eval (drift R B D Λ P)) := by
  obtain ⟨_,_,_,_,_,hb⟩ := H.setup.bounds
  obtain ⟨_,_,C,hC,h⟩ := hb.2.2.1
  let A := fun i => C*(1+‖gap B‖ * (R.h i)⁻¹)
  have hc : Cost R false A :=
    ((Cost.const R 1).add ((Cost.const R ‖gap B‖).mul (Isolate.inv R))).mul_left (Cost.const R C)
  have hf := pull (S := onSet R T) hc (on_fst R T) (fun _ => rfl)
  have he : ∀ᶠ p in (onSet R T).l, |eval (refZ R B D Λ P) p| ≤ ‖A p.1‖ ∧
      |eval (drift R B D Λ P) p| ≤ ‖A p.1‖ := by
    filter_upwards [on_mem R T,(on_fst R T).eventually (R.down.eventually h),
      (on_fst R T).eventually R.pos,(on_fst R T).eventually H.picks] with p hp hi hh hpi
    have hu := (hi _ ⟨_,hpi,rfl⟩ D H.setup.label _ (hT hp)).2
    have hv := (hu 0 (by decide)).1
    simp only [logD,iteratedDeriv_zero,Real.exp_zero,mul_one] at hv
    have hle : C * weight B.d (R.h p.1) p.2 ≤ ‖A p.1‖ := by
      unfold A
      rw [weight,div_eq_mul_inv,Real.norm_eq_abs]
      refine le_trans ?_ (le_abs_self _)
      have hx : |B.d.q p.2| ≤ ‖gap B‖ := (gap B).norm_coe_le_norm ⟨_,hT hp⟩
      gcongr
    exact ⟨hv.trans hle,(hu 1 le_rfl).1.trans hle⟩
  exact ⟨Cost.of_le hf (he.mono fun _ hi => hi.1),Cost.of_le hf (he.mono fun _ hi => hi.2)⟩

lemma Trial.z_diff (hT : T ⊆ B.d.closed) : Cost (onSet R T) true
    (fun p => eval (potF R B P F) p - eval (refZ R B D Λ P) p) :=
  fun K => on_iff.mpr ((H.zclose K).mono fun _ hi _ hx => hi _ (hT hx))

lemma Trial.z_cost (hT : T ⊆ B.d.closed) : Cost (onSet R T) false (eval (potF R B P F)) := by
  simpa only [sub_add_cancel] using (H.z_diff hT).bounded.add (H.ref_cost hT).1


end Corner.MeanSpec
