module
public import Resonant.Strip.Log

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


structure Inside (h : ℝ) (F : Field) : Prop where
  smooth : ∀ p, InBand h p → ContDiffAt ℝ ∞ F p
  per : ∀ z, |z| ≤ 2*Rlog h → Function.Periodic (fun x => F (z,x)) period

structure Slab (h : ℝ) (F : Field) : Prop where
  smooth : ContDiff ℝ ∞ F
  per : Periodic F
  off : ∀ p, ¬ InBand h p → F p = 0

namespace Inside

lemma const (h a : ℝ) : Inside h (fun _ => a) :=
  ⟨fun _ _ => contDiffAt_const,fun _ _ _ => rfl⟩

lemma add (hF : Inside h F) (hG : Inside h G) : Inside h (fun p => F p + G p) :=
  ⟨fun p hp => (hF.smooth p hp).add (hG.smooth p hp),fun z hz => (hF.per z hz).add (hG.per z hz)⟩

lemma sub (hF : Inside h F) (hG : Inside h G) : Inside h (fun p => F p - G p) :=
  ⟨fun p hp => (hF.smooth p hp).sub (hG.smooth p hp),fun z hz => (hF.per z hz).sub (hG.per z hz)⟩

lemma mul (hF : Inside h F) (hG : Inside h G) : Inside h (fun p => F p * G p) :=
  ⟨fun p hp => (hF.smooth p hp).mul (hG.smooth p hp),fun z hz => (hF.per z hz).mul (hG.per z hz)⟩

lemma div (hF : Inside h F) (hG : Inside h G) (hg : ∀ p, InBand h p → G p ≠ 0) :
    Inside h (fun p => F p / G p) :=
  ⟨fun p hp => (hF.smooth p hp).div (hG.smooth p hp) (hg p hp),
    fun z hz => (hF.per z hz).div (hG.per z hz)⟩

lemma pow (hF : Inside h F) (n : ℕ) : Inside h (fun p => F p ^ n) :=
  ⟨fun p hp => (hF.smooth p hp).pow n,fun z hz x => congrArg (· ^ n) (hF.per z hz x)⟩

lemma neg (hF : Inside h F) : Inside h (fun p => - F p) :=
  ⟨fun p hp => (hF.smooth p hp).neg,fun z hz x => congrArg Neg.neg (hF.per z hz x)⟩

end Inside

def mask (M : Cylinder) (h : ℝ) (F : Field) (p : Plane) := switch M h p.1 * F p

lemma outside (hp : ¬ InBand h p) : ∀ᶠ q in 𝓝 p, ¬ InBand h q :=
  (continuousAt_fst.abs.eventually (lt_mem_nhds (lt_of_not_ge hp))).mono
    fun _ hq => not_le_of_gt hq

lemma Valid.switch_smooth (H : Valid M h) : ContDiff ℝ ∞ (fun p : Plane => switch M h p.1) :=
  H.cut.2.1.comp (contDiff_fst.div_const _)

lemma Inside.masked (hF : Inside h F) (H : Valid M h) : Slab h (mask M h F) := by
  have hoff (p : Plane) (hp : ¬ InBand h p) : mask M h F p = 0 := by
    rw [mask,H.off (le_of_not_ge hp),zero_mul]
  refine ⟨contDiff_iff_contDiffAt.mpr fun p => ?_,fun z x => ?_,hoff⟩
  · by_cases hp : InBand h p
    · exact H.switch_smooth.contDiffAt.mul (hF.smooth _ hp)
    · exact contDiffAt_const.congr_of_eventuallyEq ((outside hp).mono hoff)
  · by_cases hz : |z| ≤ 2*Rlog h
    · exact congrArg (switch M h z * ·) (hF.per z hz x)
    · exact (hoff (z,x+period) hz).trans (hoff (z,x) hz).symm


end Corner.Strip
