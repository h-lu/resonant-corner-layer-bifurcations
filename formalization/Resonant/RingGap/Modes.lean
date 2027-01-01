module
public import Resonant.RingGap.Defect

@[expose] public noncomputable section
namespace Corner.RingGap
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
open Locality
variable {ι : Type} {R : Regime ι} {i j k n : ℕ}
  {N : ℕ} {B : Base N} {d : Data N} {D : Set (E N)} {U V F G : Family N}
  {φ ψ f g : Field N} {z w q u : X B} {v : Normal}
  {a b c r t s h κ γ L K ε η : ℝ} {x y : E N}
  {I : ι → ℕ} {α β : ι → ℝ} {Φ Ψ : ι → Field N} {Y W : ι → Family N}
  {H ν : ℕ → ℝ} {J : ℕ → ℕ} {Ψ₀ : ℕ → Field N}

structure Packet (B : Base N) (R : Regime ι) (D : Set (E N)) (V : Family N) (L : ℝ)
    (Φ : ι → Field N) (α : ι → ℝ) (Ψ : ι → Field N) : Prop where
  pos : 0 < L
  event : ∀ᶠ i in R.l, Remote B.d D (R.h i) (V (R.h i)) (Φ i) ∧
    |α i| ≤ 5/4 * R.h i^L ∧ Mode B.d (R.h i) (Φ i) (α i) (Ψ i)

lemma regular (B : Base N) (hu : SmoothN B.d V) (R : Regime ι) :
    ∀ᶠ i in R.l, At B V (R.h i) := by
  obtain ⟨ε,he,hs⟩ := interval B hu
  exact (R.down.eventually (Ioo_mem_nhdsGT he)).mono fun _ hi => hs _ hi

namespace Packet
variable (M : Packet B R D V L Φ α Ψ) (hV : Reference v B.d D V)
include M

lemma value : Cost R false α :=
  Cost.of_le (Rate.prod (Rate.const R (by norm_num : (0:ℝ) ≤ 5/4)) (Rate.power R L)
    (R.pos.mono fun _ hi => Real.rpow_nonneg hi.le _)) (M.event.mono fun _ hi => hi.2.1)

include hV

lemma potential_cost : Cost R false (fun i => pot (R.h i ^ 3) (sample B (Φ i))) := by
  obtain ⟨ε,he,hs⟩ := interval B hV.1
  have hc : Cost R false (fun i => change B (V (R.h i)) (Φ i)) :=
    Cost.of_le (show Rate R false (fun i => R.h i ^ 2) from by
      simpa using Rate.power R (2:ℝ)) (by
        filter_upwards [regular B hV.1 R,M.event] with i hi hm
        exact hm.1.norm hi)
  have ht := (Cost.const R (2:ℝ)).mul ((Isolate.inv R).mul (inv_sq R))
  refine ((pot_cost hs he hV.2.2.1 R).add (hc.smul ht)).congr ?_
  filter_upwards [regular B hV.1 R] with i hi
  rw [hi.potential,base_sample,pot,pot,change,← mul_inv,← pow_succ',← div_eq_mul_inv,
    ← smul_add,add_comm (sample B _ - _),sub_add_sub_cancel]

lemma modes : Cost R false (fun i => sample B (Ψ i)) := by
  apply fixed_cost (M.potential_cost hV) (show Cost R false (fun i => α i/(R.h i)^2)
    by simpa only [div_eq_mul_inv] using M.value.mul (inv_sq R))
  filter_upwards [M.event,R.pos] with i hi hp
  exact ⟨sample_fixed B hp hi.1.reg hi.2.2,sample_unit B hi.2.2⟩

end Packet


end Corner.RingGap
