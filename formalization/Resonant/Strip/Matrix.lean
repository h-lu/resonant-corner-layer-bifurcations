module
public import Resonant.Strip.Multiplier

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


abbrev Axis := Fin 3
abbrev Row := Axis → ℝ
abbrev Triple := Axis → ℂ
abbrev Matrix := Axis → Axis → ℝ
def val : Row := ![1,0,0]
def normal : Row := ![0,1,0]
def tangent : Row := ![0,0,1]

def dZ (M : Cylinder) (h : ℝ) (p : Plane) : Row := ![-rateZ M h p,1,0]
def dX (M : Cylinder) (h : ℝ) (p : Plane) : Row := ![-rateX M h p,-drift M p,1]

def outer (a : ℝ) (r : Row) : Matrix := fun i j => a * r i * r j

def flat (S : Scale) (M : Cylinder) (h : ℝ) (p : Plane) : Matrix :=
  outer 1 normal + outer ((h*M.ρ)^2) tangent + outer (linear S p) val

def curved (M : Cylinder) (h : ℝ) (p : Plane) : Matrix :=
  outer (fZ M h p) (dZ M h p) + outer (fX M h p) (dX M h p) + outer (fV M h p) val

def correction (S : Scale) (M : Cylinder) (h : ℝ) (i j : Axis) : Field :=
  mask M h fun p => curved M h p i j - flat S M h p i j

lemma outer_symm (a : ℝ) (r : Row) (i j : Axis) : outer a r i j = outer a r j i :=
  mul_right_comm _ _ _

lemma corrected_symm (S : Scale) (M : Cylinder) (h : ℝ) (i j : Axis) :
    correction S M h i j = correction S M h j i := by
  funext p
  simp only [correction,mask,curved,flat,Pi.add_apply,outer_symm _ _ i j]

lemma Inside.outer' {r : Plane → Row} (hF : Inside h F) (hr : ∀ i, Inside h (fun p => r p i))
    (i j : Axis) : Inside h (fun p => outer (F p) (r p) i j) :=
  (hF.mul (hr i)).mul (hr j)

lemma flat_inside (S : Scale) (M : Cylinder) (h : ℝ) (i j : Axis) :
    Inside h (fun p => flat S M h p i j) :=
  ((Inside.const h _).add (Inside.const h _)).add
    (((linear_inside S h).mul (Inside.const h _)).mul (Inside.const h _))

namespace Valid
variable (H : Valid M h)
include H

lemma dZ_inside (i : Axis) : Inside h (fun p => dZ M h p i) := by
  fin_cases i
  · exact H.rz.neg
  · exact Inside.const h 1
  · exact Inside.const h 0

lemma dX_inside (i : Axis) : Inside h (fun p => dX M h p i) := by
  fin_cases i
  · exact H.rx.neg
  · exact H.drift.neg
  · exact Inside.const h 1

lemma curved_inside (i j : Axis) : Inside h (fun p => curved M h p i j) :=
  ((H.iz.outer' H.dZ_inside i j).add (H.ix.outer' H.dX_inside i j)).add
    ((H.iv.mul (Inside.const h _)).mul (Inside.const h _))

lemma corrected (S : Scale) (i j : Axis) : Slab h (correction S M h i j) :=
  ((H.curved_inside i j).sub (flat_inside S M h i j)).masked H

end Valid


end Corner.Strip
