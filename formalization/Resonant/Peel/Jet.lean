module
public import Resonant.Peel.Source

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


namespace Jet

lemma const (a : ℝ) : Jet (fun _ => a) := fixed (Symbol.const a)
lemma core (ha : Envelope.Smooth a) : Jet (fun q => a q.p.2) := fixed (Symbol.core ha)
lemma space : Jet (fun q => q.p.1) := fixed Symbol.space

lemma neg (hu : Jet u) : Jet (fun q => -u q) := by
  simpa only [neg_one_mul] using (const (-1)).mul hu

lemma sub (hu : Jet u) (hw : Jet w) : Jet (fun q => u q - w q) := by
  simpa only [sub_eq_add_neg] using hu.add hw.neg

lemma poly (hu : Jet u) : Shear.Poly u := by
  induction hu with
  | fixed h => exact h.poly
  | time => exact Shear.Poly.time
  | slide h => exact Shear.Poly.shift h
  | series h => exact h.poly
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b
  | congr _ h a => exact FormSpeed.poly_eq a (h.mono fun _ ha => ha.symm)

lemma next (hu : Jet u) :
    ∃ F w, Symbol F ∧ Jet w ∧ ∀ᶠ q in Band.limit, u q = F q.p + q.h*w q := by
  induction hu with
  | @fixed F h =>
    exact ⟨F,_,h,const 0,Eventually.of_forall fun _ => by ring⟩
  | time =>
    exact ⟨_,_,Symbol.const 0,const 1,Eventually.of_forall fun _ => by ring⟩
  | @slide F h =>
    refine ⟨_,_,Symbol.core (core_reg h),space.mul (slide (tail_reg h)),?_⟩
    filter_upwards [Band.near.eventually (Shear.divide h)] with q hq
    exact (hq q.p.2).trans (by unfold Shear.core Band.loc; ring)
  | @series u A H =>
    refine ⟨_,_,H.reg 0,series H.tail,?_⟩
    filter_upwards [Band.pos] with q hp
    rw [quotient,mul_div_cancel₀ _ hp.ne']; ring
  | add _ _ a b =>
    obtain ⟨F,w,hF,hw,he⟩ := a
    obtain ⟨G,d,hG,hd,he'⟩ := b
    refine ⟨_,_,hF.add hG,hw.add hd,?_⟩
    filter_upwards [he,he'] with q hq hq'
    rw [hq,hq',Pi.add_apply]; ring
  | mul _ hb a b =>
    obtain ⟨F,w,hF,hw,he⟩ := a
    obtain ⟨G,d,hG,hd,he'⟩ := b
    refine ⟨_,_,hF.mul hG,(hw.mul hb).add ((fixed hF).mul hd),?_⟩
    filter_upwards [he,he'] with q hq hq'
    rw [hq,hq',Pi.mul_apply]; ring
  | congr _ h a =>
    obtain ⟨F,w,hF,hw,he⟩ := a
    exact ⟨F,w,hF,hw,(h.and he).mono fun _ ht => ht.1.trans ht.2⟩

end Jet


end Corner.Peel
