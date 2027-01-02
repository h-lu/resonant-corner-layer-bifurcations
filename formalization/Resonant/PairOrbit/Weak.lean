module
public import Resonant.ContourJets.Project

@[expose] public noncomputable section
namespace Corner.PairOrbit
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 500000
variable {S : Scale} {P Q : Problem S} {R : Resolution P}
  {u w y f g : graph S.A} {A B T : Op S} {k i j n m : ℕ}
  {a b c h s t C K r δ ρ ε γ : ℝ} {M : Cylinder} {v : Normal} {L : Levels}
  {p q : Strip.Plane} {l : ℤ} {σ : Bool} {z ξ : ℂ} {e : Meridian.H}
open Orbit Variation ContourJets
open PairContour (form)
variable {t₀ : Param} {D : Param → Op S}

def rotate (S : Scale) (M : Cylinder) (h : ℝ) (m : ℕ) (t : Param) :=
  plus S (rotateCentral S M h t + rotatePatch S M h t) ((h*m)^2)

lemma matches_op (hd : Strip.Valid M h) (S : Scale) (m : ℕ) (t : Param) :
    Matches (Strip.operator S M h m) (rotate S M h m t) t :=
  ((matched_central S M h t).add (matched_patch hd S t)).plus _

lemma matches_form (he : Matches T A t₀) (z : ℂ) :
    Matches (form T z) (form A z) t₀ := by
  intro f g
  rw [PairContour.form_pair,PairContour.form_pair,he,rotate_val,rotate_val,
    inject_val,inject_val,LinearIsometry.inner_map_map]

lemma strong (P : Problem S) : Strong (plus S P.T P.shift) := by
  refine ⟨_,P.pos,fun u => ?_⟩
  rw [plus_self]
  exact P.bound u

lemma back_pair (he : Matches P.T A t₀) (z : ℂ) (g : space) (u : graph S.A) :
    ⟪rotateL S t₀ g,form A z u⟫_ℂ = ⟪injectL S g,form P.T z (back S t₀ u)⟫_ℂ := by
  refine (rotate_dense S t₀).induction_on (p := fun u =>
    ⟪rotateL S t₀ g,form A z u⟫_ℂ = ⟪injectL S g,form P.T z (back S t₀ u)⟫_ℂ) u
    (isClosed_eq (continuous_const.inner (form A z).continuous)
      (continuous_const.inner ((form P.T z).continuous.comp (back S t₀).continuous))) ?_
  intro f
  rw [(he.plus P.shift).back_rotate (strong P),matches_form he z g f]

lemma covariance (he : Matches P.T A t₀) (hi : (form P.T z).IsInvertible)
    (hj : (form A z).IsInvertible) (e : Meridian.H) :
    action t₀ (J S.A ((form P.T z).inverse (dual S e))) =
      J S.A ((form A z).inverse (dual S (action t₀ e))) := by
  let u := (form A z).inverse (dual S (action t₀ e))
  have hp : form A z u = dual S (action t₀ e) := (hj.inverse_apply_eq.mp rfl).symm
  have heq : form P.T z (back S t₀ u) = dual S e := by
    refine lift_test S fun f hf => ?_
    change ⟪injectL S ⟨f,hf⟩,form P.T z (back S t₀ u)⟫_ℂ = _
    rw [← back_pair he,hp,dual_pair,rotate_val,LinearIsometry.inner_map_map,dual_pair]
    rfl
  exact (congrArg (fun y => action t₀ (J S.A y)) (hi.inverse_apply_eq.mpr heq.symm)).trans
    ((he.plus P.shift).back_val (strong P) u)

end Corner.PairOrbit
