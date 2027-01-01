module
public import Resonant.ShapeStrip.Patch

@[expose] public noncomputable section
namespace Corner.ShapeStrip
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}
variable {B : Block v P}

namespace Block

def op (B : Block v P) (S : Scale) (m : ℕ) (q : Plane) :=
  operator S (B.Y q.1) q.2 m

lemma OpenAt.smooth (H : B.OpenAt ρ h) (S : Scale) (m : ℕ) :
    ContDiffAt ℝ ∞ (B.op S m) (ρ,h) := by
  have hc : ContDiff ℝ ∞ (fun q : Plane => (((q.2*q.1)^2:ℝ):ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((contDiff_snd.mul contDiff_fst).pow 2)
  have ht : ContDiff ℝ ∞ (fun q : Plane => (((q.2*m)^2:ℝ):ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((contDiff_snd.mul contDiff_const).pow 2)
  have hs : ContDiff ℝ ∞ (fun q : Plane => central S (B.Y q.1) q.2) :=
    ((contDiff_const.add ((Orbit.smooth_span (E := Op S) (square (X S.A))).comp hc)).add
      contDiff_const).add contDiff_const
  exact (hs.contDiffAt.add (H.patch_smooth S)).add
    ((Orbit.smooth_span (E := Op S) (base S)).comp ht).contDiffAt

def box (B : Block v P) (ε : ℝ) := interior B.K ×ˢ Ioo (0:ℝ) ε

lemma isOpen_box (B : Block v P) (ε : ℝ) : IsOpen (B.box ε) :=
  isOpen_interior.prod isOpen_Ioo

structure Interval (B : Block v P) (ε : ℝ) : Prop where
  positive : 0 < ε
  regular : ∀ ρ ∈ interior B.K, ∀ h ∈ Ioo 0 ε, B.Regular ρ h

lemma interval (B : Block v P) : ∃ ε, B.Interval ε := by
  obtain ⟨ε,hε,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp B.regular
  exact ⟨ε,hε,fun _ hr _ hh => he hh _ (interior_subset hr)⟩

namespace Interval
variable (J : B.Interval ε)
include J

lemma at_point (hq : q ∈ B.box ε) : B.OpenAt q.1 q.2 :=
  ((B.isOpen_box ε).eventually_mem hq).mono fun _ ht => J.regular _ ht.1 _ ht.2

lemma ordered (hq : q ∈ B.box ε) (n m : ℕ) (s : Bool) :
    COrdered v (B.Y q.1) q.2 m (modeIndex n s) (B.levels q.1 q.2 n m s) :=
  (B.exact_levels (J.regular q.1 hq.1 q.2 hq.2).toValid).ordered n m s

theorem lip (n m : ℕ) (s : Bool) :
    LocallyLipschitzOn (B.box ε) (fun q => B.levels q.1 q.2 n m s) := by
  refine OpTime.level_lip B.cal (M := fun q : Plane => B.Y q.1) (H := Prod.snd)
    (fun _ hq => (J.regular _ hq.1 _ hq.2).toValid) (fun _ hq => J.ordered hq n m s) ?_
  intro S _ q hq
  obtain ⟨K,V,ht,hl⟩ :=
    (((J.at_point hq).smooth S m).hasStrictFDerivAt_fderiv (by simp)).exists_lipschitzOnWith
  exact ⟨K,V,mem_nhdsWithin_of_mem_nhds ht,hl⟩

end Interval
end Block

end Corner.ShapeStrip
