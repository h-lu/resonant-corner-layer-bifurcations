module
public import Resonant.Strip.Density

@[expose] public noncomputable section
namespace Corner.Strip
open Set Filter Topology MeasureTheory
open scoped ContDiff Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {f g w u : Wave} {U V W : WaveJet} {M : Cylinder} {v : Normal}
  {a b c h z x t ε : ℝ} {s : ℂ} {i j k m n : ℕ} {p q : ℝ × ℝ}
open Meridian
variable {S : Scale}
variable {F G : Field}
variable {u₀ u₁ : Triple} {i₀ j₀ : Axis} {r : Row} {P Q : Matrix}


def compactSet (h : ℝ) := box h ×ˢ Metric.sphere (0:Triple) 1

lemma isCompact_set (h : ℝ) : IsCompact (compactSet h) :=
  (compact_box _).prod (isCompact_sphere _ _)

lemma Inside.cont (hF : Inside h F) : ContinuousOn F (box h) :=
  fun p hp => (hF.smooth p (in_box hp)).continuousAt.continuousWithinAt

lemma Inside.coe_cont (hF : Inside h F) :
    ContinuousOn (fun t => (F t.1:ℂ)) (compactSet h) :=
  Complex.continuous_ofReal.comp_continuousOn
    (hF.cont.comp continuous_fst.continuousOn (fun _ h => h.1))

lemma Inside.lift_cont (hF : Inside h F) :
    ContinuousOn (fun t => F t.1) (compactSet h) :=
  hF.cont.comp continuous_fst.continuousOn (fun _ h => h.1)

lemma continuous_size (S : Scale) : Continuous (fun t : Plane × Triple => size S t.1 t.2) := by
  have hs := S.A.continuous
  unfold size
  fun_prop

lemma Valid.cont (d : Valid M h) :
    ContinuousOn (fun t => localEnergy M h t.1 t.2) (compactSet h) := by
  have hu (i : Axis) : ContinuousOn (fun t => t.2 i) (compactSet h) :=
    ((continuous_apply i).comp continuous_snd).continuousOn
  exact ((d.iz.lift_cont.mul (((hu 1).sub (d.rz.coe_cont.mul (hu 0))).norm.pow 2)).add
    (d.ix.lift_cont.mul ((((hu 2).sub (d.drift.coe_cont.mul (hu 1))).sub
    (d.rx.coe_cont.mul (hu 0))).norm.pow 2))).add (d.iv.lift_cont.mul ((hu 0).norm.pow 2))

lemma Valid.shift_exists (d : Valid M h) (S : Scale) :
    ∃ a > 0, S.d ≤ a ∧ ∀ p ∈ box h, 0 < fV M h p + a := by
  obtain ⟨C,hC⟩ := (compact_box h).exists_bound_of_continuousOn d.iv.cont
  refine ⟨|S.d|+|C|+1,by positivity,by linarith [le_abs_self S.d,abs_nonneg C],fun p hp => ?_⟩
  have he := hC p hp
  rw [Real.norm_eq_abs] at he
  linarith [neg_le_abs (fV M h p),le_abs_self C,abs_nonneg S.d]

lemma Valid.strict (d : Valid M h) (hp : InBand h p) (ha : 0 < fV M h p + a)
    (hu : u₀ ≠ 0) : 0 < localEnergy M h p u₀ + a*‖u₀ 0‖^2 := by
  have hz := d.fZ_pos hp
  have hx := d.fX_pos hp
  rw [localEnergy,add_assoc,← add_mul]
  by_cases h₀ : u₀ 0 = 0
  · simp only [h₀,mul_zero,sub_zero,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,add_zero]
    by_cases h₁ : u₀ 1 = 0
    · have h₂ : u₀ 2 ≠ 0 := by
        intro he
        apply hu
        funext i
        fin_cases i
        · exact h₀
        · exact h₁
        · exact he
      simp only [h₁,mul_zero,sub_zero]
      positivity
    · positivity
  · positivity


end Corner.Strip
