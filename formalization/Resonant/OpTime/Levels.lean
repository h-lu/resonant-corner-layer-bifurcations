module
import TauCeti.Analysis.Calculus.Rademacher
public import Resonant.OpTime.Operator

@[expose] public noncomputable section
namespace Corner.OpTime
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {P Q : Problem S}
  {u w y : graph S.A} {A B T : Op S} {k i j n m : ℕ}
  {a b c h s t C K r δ ρ ε : ℝ} {M : Cylinder} {v : Normal} {L : Levels}
open Strip
variable {p : Plane} {i₀ j₀ : Axis}


lemma read_level (hs : S.L.potential = v.lower) (b : Strip.Bound S M h)
    (R : Resolution (b.problem m)) (ho : COrdered v M h m (n+1) a) : a = R.val n := by
  let D := b.data hs m
  choose e he hu using D.entry R (Orbit.regular b m)
  exact Azimuth.unique ho (D.ordered R he (orth_fields R.basis hu) n)

lemma ordered (hs : S.L.potential = v.lower) (hd : Valid M h) (ho : COrdered v M h m n a) :
    Rayleigh.Ordered (operator S M h m) (n-1) a := by
  let b := hd.bound S
  obtain ⟨R⟩ := resolve (b.problem m)
  have hn : 0 < n := by obtain ⟨_,i,_,_,_,hi,_⟩ := ho; omega
  exact ⟨_,R,rfl,read_level hs b R (by rwa [Nat.sub_add_cancel hn])⟩

lemma level_lip (hv : Calibrated v) {Z : Type} [PseudoMetricSpace Z] {I : Set Z}
    {M : Z → Cylinder} {H f : Z → ℝ}
    (hd : ∀ x ∈ I, Valid (M x) (H x))
    (hl : ∀ x ∈ I, COrdered v (M x) (H x) m n (f x))
    (hs : ∀ S : Scale, S.L.potential = v.lower →
      LocallyLipschitzOn I (fun x => operator S (M x) (H x) m)) :
    LocallyLipschitzOn I f := by
  obtain ⟨S,hS⟩ := scale hv.1
  exact Rayleigh.lipschitz (hs S hS) (fun x hx => ordered hS (hd x hx) (hl x hx))

structure Interval (v : Normal) (M : Cylinder) (L : Levels) (ε : ℝ) : Prop where
  valid : ∀ h ∈ Ioo 0 ε, Regular M h
  labels : ∀ h ∈ Ioo 0 ε, ∀ n m s, COrdered v M h m (modeIndex n s) (L h n m s)

lemma interval (hm : ModelSmooth M) (hl : Enumerates v M L) :
    ∃ ε > 0, Interval v M L ε := by
  obtain ⟨ε,hε,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ((regular hm).and hl)
  exact ⟨ε,hε,fun _ hx => (hh hx).1,fun _ hx => (hh hx).2⟩

namespace Interval
variable (H : Interval v M L ε)
include H

theorem lip (hv : Calibrated v) (n m : ℕ) (s : Bool) :
    LocallyLipschitzOn (Ioo 0 ε) (fun h => L h n m s) := by
  refine level_lip hv (M := fun _ => M) (H := id) (fun x hx => (H.valid x hx).toValid)
    (fun x hx => H.labels x hx n m s) ?_
  intro S _ h hh
  have he := (isOpen_Ioo.eventually_mem hh).mono H.valid
  obtain ⟨K,U,hu,hk⟩ :=
    ((smooth he S m).hasStrictFDerivAt_fderiv (by simp)).exists_lipschitzOnWith
  exact ⟨K,U,mem_nhdsWithin_of_mem_nhds hu,hk⟩

theorem ae (hv : Calibrated v) :
    ∀ᵐ h ∂volume.restrict (Ioo 0 ε), ∀ n m s, DifferentiableAt ℝ (fun a => L a n m s) h := by
  simp_rw [ae_all_iff]
  intro n m s
  exact (ae_restrict_iff' measurableSet_Ioo).mpr
    (LocallyLipschitzOn.ae_differentiableAt_of_mem (H.lip hv n m s) isOpen_Ioo)

end Interval

end Corner.OpTime
