module
public import Resonant.Orbit.Pair

@[expose] public noncomputable section
namespace Corner.Orbit
open Set Filter Topology MeasureTheory
open scoped ContDiff Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {f g w u : Wave} {U V W : WaveJet} {M : Cylinder} {v : Normal}
  {a b c h z x t ε : ℝ} {s : ℂ} {i j k m n : ℕ} {p q : ℝ × ℝ}
open Meridian
variable {S : Scale} {y y₁ : H} {v₀ v₁ : graph S.A}
variable {r r₀ r₁ : Param}

variable {T P : Op S} {D : Param → Op S}
open Strip
variable {F : Plane → ℝ} {i₀ j₀ : Axis} {I : Finset Index}

def axialOp (S : Scale) (r : Param) : graph S.A →L[ℂ] H :=
  Meridian.Z S.A - (Complex.I*r.2) • J S.A

def rotateSlot (S : Scale) (i : Axis) (r : Param) : graph S.A →L[ℂ] H :=
  ![J S.A,axialOp S r,X S.A] i

lemma axial_val (S : Scale) (f : space) (r : Param) :
    axialOp S r (rotateL S r f) = action r (Meridian.Z S.A (injectL S f)) := by
  change rep (dz (move r f.val)) - (Complex.I*r.2) • rep (move r f.val) =
    action r (rep (dz f.val))
  rw [move_z f.property,← ((action_rep (dz_rapid f.property) r).add
    ((read (mem (move_rapid f.property r))).smul _)).val,add_sub_cancel_right]

lemma angle_val (S : Scale) (f : space) (r : Param) :
    X S.A (rotateL S r f) = action r (X S.A (injectL S f)) := by
  change rep (dx (move r f.val)) = action r (rep (dx f.val))
  rw [move_x f.property,act (dx_rapid f.property)]

lemma slot_val (S : Scale) (i : Axis) (f : space) (r : Param) :
    rotateSlot S i r (rotateL S r f) = action r (slot S i (injectL S f)) := by
  fin_cases i
  · exact rotate_val S f r
  · exact axial_val S f r
  · exact angle_val S f r

lemma matched_square (S : Scale) (i : Axis) (r : Param) :
    Matches (square (slot S i)) (square (rotateSlot S i r)) r := by
  intro g f
  rw [square_pair,square_pair,slot_val,slot_val,LinearIsometry.inner_map_map]

lemma commute (hF : Slab h F) (r : Param) (y : H) :
    mult (translatedField F r.1) (action r y) = action r (mult F y) := by
  refine induction (P := fun y =>
    mult (translatedField F r.1) (action r y) = action r (mult F y))
    (isClosed_eq ((mult _).continuous.comp (action r).continuous)
      ((action r).continuous.comp (mult _).continuous)) (fun f hf => ?_) y
  rw [(hF.good.rep (read (mem hf))).val]
  refine (((slab_uniform hF).good _).rep (action_rep hf r)).eq ?_
  refine (action_rep (mul_rapid hF.rapid hf) r).congr ?_
  filter_upwards with p
  simp only [Function.uncurry,move_apply,Pi.mul_apply,asWave,translatedField]
  rw [add_comm r.1 p]
  exact mul_left_comm _ _ _

def rotateEntry (S : Scale) (F : Plane → ℝ) (i j : Axis) (r : Param) : Op S :=
  (ContinuousLinearMap.adjoint (rotateSlot S i r)).comp
    ((mult (translatedField F r.1)).comp (rotateSlot S j r))

def rotatePatch (S : Scale) (M : Cylinder) (h : ℝ) (r : Param) : Op S :=
  ∑ i, ∑ j, rotateEntry S (correction S M h i j) i j r

lemma matched_entry (hF : Slab h F) (S : Scale) (i j : Axis) (r : Param) :
    Matches (entry S F i j) (rotateEntry S F i j r) r := by
  intro g f
  rw [rotateEntry,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.comp_apply,slot_val,slot_val,commute hF,LinearIsometry.inner_map_map,
    entry_pair]

lemma matched_patch (d : Valid M h) (S : Scale) (r : Param) :
    Matches (patch S M h) (rotatePatch S M h r) r :=
  Matches.sum fun i _ => Matches.sum fun j _ => matched_entry (d.corrected S i j) _ _ _ _


end Corner.Orbit
