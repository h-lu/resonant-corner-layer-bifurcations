module
public import Resonant.ShapeBox.Rotation
public import Resonant.Compass.Direction

@[expose] public noncomputable section
namespace Corner.ShapeFrame
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip Quartic Compass
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {P : Problem S} {R : Resolution P}
  {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {k i j n m : ℕ} {a b c h s t C K r ε : ℝ} {σ τ : Bool}
  {u w f g e d ξ ζ : Wave} {α β γ μ : ℂ} {Y Z : Meridian.H}
open Passage (ix)
open ShapePair (Rim Marks)
variable {V : Revolution} {B : ShapeStrip.Block v V} {ρ δ A : ℝ}

lemma in_pair (H : Rim L h n m a r) (hn : n ≠ 0) (he : Marks R L h m)
    {y : graph S.A} (hy : P.Eigen (L h n m σ) y) :
    Doublet.Inside R (ix n false) (ix n true) y := by
  intro k h₁ h₂
  have hv : R.val k ≠ L h n m σ := by
    intro h
    exact ((H.is_pair hn he k).mp (by rw [h]; exact H.both σ)).elim h₁ h₂
  have ht := Rayleigh.eigen_left (R.eig k) y
  rw [(P.eigen_iff _ _).mp hy,R.image] at ht
  exact (mul_eq_zero.mp (show ((R.val k:ℂ)-L h n m σ)*Duo.coeff R y k = 0 by
    rw [Duo.coeff,sub_mul,ht,sub_self])).resolve_left
      (sub_ne_zero.mpr (by exact_mod_cast hv))

structure Plane (B : Strip.Bound S M h) (R : Resolution (B.problem m)) (v : Normal)
    (L : Levels) (n : ℕ) (e d : Wave) : Prop extends Compass.Space v M L h n m e d where
  low : Meridian.Rep (Meridian.unit • R.basis (ix n false)) e
  high : Meridian.Rep (Meridian.unit • R.basis (ix n true)) d

lemma plane (H : Rim L h n m a r) (hn : n ≠ 0) (hs : S.L.potential = v.lower)
    (b : Strip.Bound S M h) (R : Resolution (b.problem m)) (he : Marks R L h m) :
    ∃ e d, Plane b R v L n e d := by
  choose f hf hr using (b.data hs m).entry R (Orbit.regular b m)
  have hv (σ : Bool) : CMode v M h m (L h n m σ) (f (ix n σ)) := by
    rw [← he]; exact hf _
  have E : Quartic.Duo (f (ix n false)) (f (ix n true)) :=
    ⟨(hv false).1,(hv true).1,(hv false).2.1,(hv true).2.1,
      orth_fields R.basis hr _ _ (ShapePair.diff hn)⟩
  refine ⟨_,_,⟨E,hv false,hv true,?_⟩,hr _,hr _⟩
  intro σ w hw
  have hg : (b.problem m).Eigen (L h n m σ) (Meridian.lift S hw.1) :=
    (((b.data hs m).classical hw.1).mp hw).2
  exact Compass.covering hw.1 E (hr _) (hr _) (in_pair H hn he hg)

lemma frame (H : Rim L h n m a r) (hn : n ≠ 0) (hs : S.L.potential = v.lower)
    (hd : Strip.Valid M h) (ho : ∀ k s, COrdered v M h m (modeIndex k s) (L h k m s))
    (hf : rapidWave f) :
    ∃ u, PairFrame v M L h n m u ∧ Oriented f u := by
  let b := hd.bound S
  obtain ⟨R⟩ := resolve (b.problem m)
  obtain ⟨e,d,E⟩ := plane H hn hs b R (ShapePair.marks hs b R ho)
  obtain ⟨u,hu⟩ := Compass.frame E.toSpace
  exact orient hu hf

end Corner.ShapeFrame
