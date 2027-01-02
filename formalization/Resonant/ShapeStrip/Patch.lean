module
public import Resonant.ShapeStrip.Matrix

@[expose] public noncomputable section
namespace Corner.ShapeStrip
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}
variable {B : Block v P}

namespace Block.Regular
variable (D : B.Regular ρ h)
include D

lemma switched (p : Plane) : Joint (fun w p => switch (B.Y w.1) w.2 p.1) ρ h p :=
  (D.toRegular.switch_at p).comp (f := fun q : Plane × Plane => (q.1.2,q.2))
    ((ρ,h),p) (contDiffAt_fst.snd.prodMk contDiffAt_snd)

lemma corrected_at (S : Scale) (p : Plane) (i j : Axis) :
    Joint (fun w => Strip.correction S (B.Y w.1) w.2 i j) ρ h p := by
  by_cases hp : InBand h p
  · exact (D.switched p).mul ((D.curved_reg hp i j).sub (flat_reg B S ρ h p i j))
  have he := (OpTime.log_smooth D.hp).comp (f := fun q : Plane × Plane => q.1.2)
    ((ρ,h),p) contDiffAt_fst.snd
  have hf : ContinuousAt (fun q : Plane × Plane => 2 * Rlog q.1.2) ((ρ,h),p) :=
    continuousAt_const.mul he.continuousAt
  have ht : ∀ᶠ q : Plane × Plane in 𝓝 ((ρ,h),p), 2 * Rlog q.1.2 < |q.2.1| :=
    hf.eventually_lt continuousAt_snd.fst.abs (lt_of_not_ge hp)
  apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
  filter_upwards [ht,he.continuousAt.eventually (lt_mem_nhds D.log)] with q hq hh
  change 0 < Rlog q.1.2 at hh
  have hz : switch (B.Y q.1.1) q.1.2 q.2.1 = 0 := by
    by_contra hn
    have hu : |q.2.1 / Rlog q.1.2| < 2 :=
      abs_lt.mpr (D.cut.2.2.2 (subset_tsupport _
        (show _ ∈ Function.support (B.Y ρ).cutoff from hn)))
    rw [abs_div,abs_of_pos hh] at hu
    exact hq.not_ge ((div_lt_iff₀ hh).mp hu).le
  simp only [Function.uncurry,Strip.correction,mask,hz,zero_mul]

end Block.Regular

namespace Block.OpenAt
variable (H : B.OpenAt ρ h)
include H

lemma local_field (S : Scale) (i j : Axis) :
    OpTime.Local (fun q : Plane => Strip.correction S (B.Y q.1) q.2 i j) (2*(Rlog h+1)) (ρ,h) := by
  have hh : 0 < h := H.self_of_nhds.hp
  have ht := (OpTime.log_smooth hh).comp (f := Prod.snd) (ρ,h) contDiffAt_snd
  filter_upwards [H,ht.continuousAt.eventually (Iic_mem_nhds (lt_add_one _))]
    with q hq hb
  refine ⟨fun p => hq.corrected_at S p i j,(hq.corrected S i j).per,
    fun p hp => (hq.corrected S i j).off p (not_le_of_gt ?_)⟩
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb (by norm_num)) hp

lemma patch_smooth (S : Scale) :
    ContDiffAt ℝ ∞ (fun q : Plane => patch S (B.Y q.1) q.2) (ρ,h) :=
  ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => (H.local_field S i j).entry S i j

end Block.OpenAt

end Corner.ShapeStrip
