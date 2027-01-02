module
public import Resonant.Peel.Iterate

@[expose] public noncomputable section
namespace Corner.Peel
open Set Filter Topology Metric MeasureTheory TopologicalSpace Strip Band Shear Asymptotics
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {F G : Strip.Field} {f g a : Line} {v : Normal} {M : Cylinder} {S : Meridian.Scale}
  {k j i n m : ℕ} {r h s t z x y b C : ℝ} {u w e d : Point → ℝ}
  {I J : Axis} {p : Plane} {q : Point} {A : ℕ → Strip.Field} {l : ℤ}
  {d₁ : Data 2} {D : Set (Corner.E 2)} {U : Family 2}
open Envelope


lemma Jet.leading (hu : Jet u)
    (hl : Shear.Lin u 0 (fun q => F q.p)) :
    ∃ w A, Source w A ∧ A 0 = F ∧ ∀ᶠ q in Band.limit, u q = q.h*w q := by
  obtain ⟨hf,e,he,hh⟩ := hl
  obtain ⟨G,w,hG,hw,h⟩ := hu.next
  have hzero : G = 0 := by
    refine unique ((hf.add (Shear.Poly.time.mul he)).sub hw.poly) ?_
    filter_upwards [h,hh] with q h₁ h₂
    linarith only [h₁,h₂]
  have heq : ∀ᶠ q in Band.limit, u q = q.h * w q := by simpa [hzero] using h
  obtain ⟨A,hA⟩ := hw.source
  refine ⟨w,A,hA,?_,heq⟩
  obtain ⟨d,hd,h₃⟩ := hA.rem 1
  apply compare hd he
  filter_upwards [h₃,heq,hh,Band.pos] with q hg h₁ h₂ hp
  have hw' : w q = F q.p + q.h*e q := by rw [zero_add,h₁] at h₂; exact mul_left_cancel₀ hp.ne' h₂
  simpa [sample] using hg.symm.trans hw'


end Corner.Peel
