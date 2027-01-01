module
public import Resonant.FormSpeed.Estimate

@[expose] public noncomputable section
namespace Corner.FormSpeed
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {P Q : Problem S}
  {u w y : graph S.A} {A B T : Op S} {k i j n m : ℕ}
  {a b c h s t C K r δ ρ ε : ℝ} {M : Cylinder} {v : Normal} {L : Levels}
open Strip
variable {p : Plane} {i₀ j₀ : Axis}

open Rayleigh Doublet
open scoped BoundedContinuousFunction
variable {F G : ℝ → Strip.Field} {g f : Wave} {Y Y₁ Y₂ : H} {d z x : ℝ}
  {p₁ : Ripple.Window v M} {X₀ : ℂ × ℂ}
open Band Shear Asymptotics
variable {q : Band.Point} {W : Strip.Field} {u₀ : Point → ℝ}
  {d₁ : Data 2} {D : Set (Corner.E 2)} {U : Family 2}


def obs (F : ℝ → Strip.Field) (q : Point) := F q.h q.p

structure Tame (F : ℝ → Strip.Field) : Prop where
  val : Poly (obs F)
  rate : Poly (obs (dot F))
  diff : ∀ᶠ q in Band.limit, DifferentiableAt ℝ (fun t => F t q.p) q.h

lemma poly_eq {u w : Point → ℝ} (hu : Poly u) (he : u =ᶠ[Band.limit] w) : Poly w := by
  obtain ⟨m,h⟩ := hu
  exact ⟨m,h.congr' he EventuallyEq.rfl⟩

namespace Tame

lemma fixed (hW : Poly (fun q => W q.p)) : Tame (fun _ => W) := by
  refine ⟨hW,poly_eq (Shear.Poly.const 0) ?_,Eventually.of_forall fun _ => differentiableAt_const _⟩
  exact Eventually.of_forall fun _ => (deriv_const _ _).symm

lemma const (a : ℝ) : Tame (fun _ _ => a) :=
  fixed (W := fun _ => a) (Shear.Poly.const a)

lemma time : Tame (fun t _ => t) := by
  refine ⟨Poly.time,poly_eq (Shear.Poly.const 1) ?_,Eventually.of_forall fun _ => differentiableAt_id⟩
  exact Eventually.of_forall fun _ => (hasDerivAt_id' _).deriv.symm

lemma congr (hf : Tame F)
    (he : ∀ᶠ q in Band.limit, (fun t => G t q.p) =ᶠ[𝓝 q.h] (fun t => F t q.p)) :
    Tame G :=
  ⟨poly_eq hf.val (he.mono fun _ h => h.self_of_nhds.symm),
    poly_eq hf.rate (he.mono fun _ h => h.deriv_eq.symm),
    (hf.diff.and he).mono fun _ h => h.1.congr_of_eventuallyEq h.2⟩

lemma add (hf : Tame F) (hg : Tame G) : Tame (fun t p => F t p + G t p) := by
  refine ⟨hf.val.add hg.val,poly_eq (hf.rate.add hg.rate) ?_,(hf.diff.and hg.diff).mono
    fun _ h => h.1.add h.2⟩
  filter_upwards [hf.diff,hg.diff] with q h k
  exact (h.hasDerivAt.add k.hasDerivAt).deriv.symm

lemma sub (hf : Tame F) (hg : Tame G) : Tame (fun t p => F t p - G t p) := by
  refine ⟨hf.val.sub hg.val,poly_eq (hf.rate.sub hg.rate) ?_,(hf.diff.and hg.diff).mono
    fun _ h => h.1.sub h.2⟩
  filter_upwards [hf.diff,hg.diff] with q h k
  exact (h.hasDerivAt.sub k.hasDerivAt).deriv.symm

lemma neg (hf : Tame F) : Tame (fun t p => -F t p) := by
  simpa only [zero_sub] using (const 0).sub hf

lemma mul (hf : Tame F) (hg : Tame G) : Tame (fun t p => F t p * G t p) := by
  refine ⟨hf.val.mul hg.val,poly_eq ((hf.rate.mul hg.val).add (hf.val.mul hg.rate)) ?_,
    (hf.diff.and hg.diff).mono fun _ h => h.1.mul h.2⟩
  filter_upwards [hf.diff,hg.diff] with q h k
  exact (h.hasDerivAt.mul k.hasDerivAt).deriv.symm

end Tame


end Corner.FormSpeed
