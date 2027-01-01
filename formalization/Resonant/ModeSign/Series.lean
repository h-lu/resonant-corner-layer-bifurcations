module
public import Resonant.ModeSign.Entry

@[expose] public noncomputable section
namespace Corner.ModeSign
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open ModeTrial (density Moments limitB limitC)
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling} {S : Meridian.Scale}
  {a b c r s h t x y z d l ε u w : ℝ} {J₀ : Line}

open Tangential.LineForm Energy

lemma series (hv : Calibrated v) (hJ : Moments v J₀) :
    ∃ (ι : Type) (e x : ι → ℝ), (∀ i, e i = -v.a ∨ 0 < e i) ∧
      ∀ t, 0 ≤ t → t ≠ 1 → HasSum (fun i => entry (e i) v.a (x i) t) (J₀ t) := by
  obtain ⟨B,d,hs⟩ := shift hv.lower
  let f : Line := fun z => v.φ z ^ 2
  have hc : Continuous f := hv.smooth.continuous.pow 2
  have hi : MemLp f 2 volume := (hv.tail.value.pow (by decide : 0 < 2)).mem hc
  let F : H := hi.toLp f
  have hf : ⇑F =ᵐ[volume] fun z => v.φ z ^ 2 := hi.coeFn_toLp
  obtain ⟨s,b,κ,E,hj,he,_⟩ := basis hs.lower
  have hl (i) : κ i-d = -v.a ∨ 0 < κ i-d := by
    have hn : ‖J B (E i)‖ = 1 := by rw [hj]; exact b.orthonormal.1 _
    have hm := (he i).mode hn hs.equation
    exact ground_or_pos hv (mode_of_transfer hm.1 hm.2)
  refine ⟨_,fun i => κ i-d,fun i => ⟪F,J B (E i)⟫,hl,?_⟩
  intro t ht hn
  obtain ⟨w,hw,hw',_⟩ := solve hs (hv.no_level ht hn) hc hi
  have hr : ResolventMoment v t ⟪F,J B w⟫ :=
    ⟨_,hw',hi.integrable_mul hw'.mem,inner_ae hf (rep_ae _)⟩
  rw [Quartic.moment_unique hv ht hn (hJ _ ht hn) hr]
  refine (b.hasSum_inner_mul_inner F (J B w)).congr fun s => Finset.sum_congr rfl (fun i _ => ?_)
  have h₁ := Cubic.entry hw (he i)
  dsimp only
  rw [← hj,entry,eq_div_iff (denominator hv.a_pos (hl i) ht hn)]
  change _ = ⟪F,J B (E i)⟫ at h₁
  linear_combination ⟪F,J B (E i)⟫ * h₁

end Corner.ModeSign
