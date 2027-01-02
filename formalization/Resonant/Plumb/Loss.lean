module
public import Resonant.Weave.Product

@[expose] public noncomputable section
namespace Corner.Plumb
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Outside RefBuild Mobile Shore Sample NormalODE
variable {ι κ X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {x : X} {f : X → Y} {g : Y → Z} {a : ι → X} {F : ι → X → Y}
  {G : ι → Y → Z} {H : ι → X → Z} {w : ι → ℝ} {i j k n : ℕ} {C D : ℝ}
open Gauge Lens OuterPath Weave FirstTrace
variable {q : ι → ℝ} {U : ι → X → ℝ} {B : ι → X → ℝ} {V : ι → Y → ℝ}


/-- At order k the coordinate change may cost q^k. -/
structure Loss (w q : ι → ℝ) (a : ι → X) (U : ι → X → ℝ) : Prop where
  pos : ∀ i, 0 < w i
  scale : ∀ i, 1 ≤ q i
  smooth : ∀ i, ContDiffAt ℝ ∞ (U i) (a i)
  bound : ∀ k : ℕ, ∃ C > 0, ∀ i,
    ‖iteratedFDeriv ℝ k (U i) (a i)‖ ≤ C*w i*q i^k

namespace Loss
lemma congr (h : Loss w q a U) (he : ∀ i, B i =ᶠ[𝓝 (a i)] U i) : Loss w q a B := by
  refine ⟨h.pos,h.scale,fun i => (h.smooth i).congr_of_eventuallyEq (he i),fun k => ?_⟩
  obtain ⟨C,hC,hb⟩ := h.bound k
  exact ⟨C,hC,fun i => ((he i).iteratedFDeriv ℝ k).eq_of_nhds ▸ hb i⟩

lemma reindex (h : Loss w q a U) (σ : κ → ι) :
    Loss (w ∘ σ) (q ∘ σ) (a ∘ σ) (U ∘ σ) := by
  refine ⟨fun _ => h.pos _,fun _ => h.scale _,fun _ => h.smooth _,fun k => ?_⟩
  obtain ⟨C,hC,hb⟩ := h.bound k
  exact ⟨C,hC,fun _ => hb _⟩

lemma pull (hq : ∀ i, 1 ≤ q i) (hv : Weighted w (fun i => F i (a i)) V)
    (ht : Tame a (fun i => (q i)⁻¹ • F i)) :
    Loss w q a (fun i => V i ∘ F i) := by
  have hp (i) := zero_lt_one.trans_le (hq i)
  have hf : Weighted q a F := Weighted.restore hp ht
  refine ⟨hv.pos,hq,fun i => (hv.smooth i).comp _ (hf.smooth i),fun k => ?_⟩
  obtain ⟨C,hC,hc⟩ := up_to hv k
  obtain ⟨D,hD,hd⟩ := ht.powers k
  have hd' := zero_lt_one.trans_le hD
  refine ⟨k.factorial*C*D^k,by positivity,fun i => ?_⟩
  have hb (j : ℕ) (hj : 1 ≤ j) (hk : j ≤ k) :
      ‖iteratedFDeriv ℝ j (F i) (a i)‖ ≤ (D*q i)^j := by
    have hh := hd i j hj hk
    rw [iteratedFDeriv_const_smul_apply ((hf.smooth i).of_le (by simp)),
      norm_smul,Real.norm_of_nonneg (inv_pos.mpr (hp i)).le,inv_mul_le_iff₀ (hp i),mul_comm] at hh
    rw [mul_pow]
    exact hh.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ (hq i) (by omega)) (by positivity))
  refine (Sample.composition (hv.smooth i) (hf.smooth i) (hc i) hb).trans_eq ?_
  rw [mul_pow]
  ring

lemma orders (h : Loss w q a U) (k : ℕ) :
    ∃ C > 0, ∀ i, ∀ j ≤ k, ‖iteratedFDeriv ℝ j (U i) (a i)‖ ≤ C*w i*q i^k := by
  induction k with
  | zero =>
    obtain ⟨C,hC,hc⟩ := h.bound 0
    exact ⟨C,hC,fun i j hj => (Nat.eq_zero_of_le_zero hj) ▸ hc i⟩
  | succ k ih =>
    obtain ⟨C,hC,hc⟩ := ih
    obtain ⟨D,hD,hd⟩ := h.bound (k+1)
    refine ⟨max C D,by positivity,fun i j hj => ?_⟩
    have := h.pos i
    have ht := h.scale i
    rcases hj.eq_or_lt with rfl|hj
    · exact (hd i).trans (by gcongr; exact le_max_right ..)
    exact (hc i j (by omega)).trans (by gcongr; exact le_max_left ..; omega)
end Loss

end Corner.Plumb
