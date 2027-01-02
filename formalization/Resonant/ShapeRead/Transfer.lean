module
public import Resonant.ShapeRead.Estimate

@[expose] public noncomputable section
namespace Corner.ShapeRead
open Set Filter Topology Metric MeasureTheory Meridian Strip Away Mixed
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open ShapeBox (Hub)
open ShapeOrbit (observe)
open Orbit (translate grad action coefficientX coefficientZ localTest)
variable {i j k l m n : ℕ} {x z t : ℝ} {p q : Plane} {f : Wave} {y : Hub} {u : H}
  {W : Plane → Wave} {G : Hub → H} {ι : Type} {R : Regime ι} {b : Bool}
variable {X Y Z V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {a : X} {r : Y} {d : V}
  {F : X × Y → Z} {A : V → X × Y → Z} {g : ι → X × Y → Z}

variable {D : X → Plane → Wave} {K : Set X}

lemma family_valid (h : ContDiffAt ℝ ∞ (fun p : X × Hub => observe (D p.1) p.2) (a,0))
    (hr : ∀ᶠ y : Hub in 𝓝 0, rapidWave (D a y.1)) :
    Valid (D a) :=
  ⟨h.comp (f := fun y : Hub => (a,y)) 0 (contDiffAt_const.prodMk contDiffAt_id),hr⟩

theorem compact (hk : IsCompact K)
    (h : ∀ p ∈ K, ContDiffAt ℝ ∞ (fun q : X × Hub => observe (D q.1) q.2) (p,0))
    (hr : ∀ p ∈ K, ∀ᶠ y : Hub in 𝓝 0, rapidWave (D p y.1)) (i j k l : ℕ) :
    ∃ C > 0, ∀ p ∈ K, Estimate (D p) i j k l C := by
  obtain ⟨C,hC,he⟩ := uniform (D := fun p => observe (D p)) hk h i j k l
  refine ⟨C,hC,fun p hp => ?_⟩
  have hv := family_valid (D := D) (h p hp) (hr p hp)
  exact Estimate.mono ⟨hv,hv.estimate i j k l⟩ (he p hp)

theorem small {D : ι → Plane → Wave}
    (h : ∀ n, Mixed.Path R (fun _ => 0) true n (fun i => observe (D i)))
    (hr : ∀ᶠ p in R.l, ∀ᶠ y : Hub in 𝓝 0, rapidWave (D p y.1)) (i j k l m : ℕ) :
    ∀ᶠ p in R.l, Estimate (D p) i j k l ((R.h p)^m) := by
  have he := size_cost h i j k l
  filter_upwards [hr,(h 0).reg,he (m:ℝ)] with p hp hs ht
  have hv : Valid (D p) := ⟨hs,hp⟩
  rw [Real.rpow_natCast] at ht
  exact Estimate.mono ⟨hv,hv.estimate i j k l⟩ ((Real.le_norm_self _).trans ht)

end Corner.ShapeRead
