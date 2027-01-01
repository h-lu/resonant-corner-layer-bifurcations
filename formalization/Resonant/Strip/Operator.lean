module
public import Resonant.Strip.Multiply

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
variable {u₀ u₁ : Triple} {i₀ j₀ : Axis} {r : Row} {P Q : Matrix}
variable {y y₁ : H} {u₂ v₂ : graph S.A} {D D' : graph S.A →L[ℂ] H}


def slot (S : Scale) (i : Axis) : graph S.A →L[ℂ] H := ![J S.A,Meridian.Z S.A,X S.A] i
def atSlot (U : WaveJet) (i : Axis) : Wave := ![U.val,U.z,U.x] i

lemma slot_rep (hu : Represents u₂ U) (i : Axis) : Rep (slot S i u₂) (atSlot U i) := by
  fin_cases i
  · exact hu.val
  · exact hu.z
  · exact hu.x

lemma slot_at (U : WaveJet) (i : Axis) (p : Plane) :
    atSlot U i p.1 p.2 = triple U p i := by fin_cases i <;> rfl

def square (D : graph S.A →L[ℂ] H) : Op S := (ContinuousLinearMap.adjoint D).comp D

def central (S : Scale) (M : Cylinder) (h : ℝ) : Op S :=
  square (Meridian.Z S.A) + (((h*M.ρ)^2:ℝ):ℂ) • square (X S.A) + square (B S.A) +
  ((1-S.d:ℝ):ℂ) • square (J S.A)

def entry (S : Scale) (F : Field) (i j : Axis) : Op S :=
  (ContinuousLinearMap.adjoint (slot S i)).comp ((mult F).comp (slot S j))

def patch (S : Scale) (M : Cylinder) (h : ℝ) : Op S :=
  ∑ i, ∑ j, entry S (correction S M h i j) i j

def operator (S : Scale) (M : Cylinder) (h : ℝ) (m : ℕ) : Op S :=
  plus S (central S M h + patch S M h) ((h*m)^2)

lemma square_pair (D : graph S.A →L[ℂ] H) (u w : graph S.A) :
    ⟪u,square D w⟫_ℂ = ⟪D u,D w⟫_ℂ := ContinuousLinearMap.adjoint_inner_right _ _ _

lemma entry_pair (F : Field) (i j : Axis) (u w : graph S.A) :
    ⟪u,entry S F i j w⟫_ℂ = ⟪slot S i u,mult F (slot S j w)⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_right _ _ _

def Symmetric (T : Op S) := ∀ u w, ⟪T u,w⟫_ℂ = ⟪u,T w⟫_ℂ

lemma symmetric_square (D : graph S.A →L[ℂ] H) : Symmetric (square D) := by
  intro u w
  rw [square_pair]
  exact ContinuousLinearMap.adjoint_inner_left _ _ _

lemma Symmetric.add {T R : Op S} (hT : Symmetric T) (hR : Symmetric R) : Symmetric (T+R) := by
  intro u w
  rw [add_apply,add_apply,
    inner_add_left,inner_add_right,hT u w,hR u w]

lemma Symmetric.scale {T : Op S} (hT : Symmetric T) (a : ℝ) : Symmetric ((a:ℂ) • T) := by
  intro u w
  rw [smul_apply,smul_apply,inner_scale_left,
    inner_scale_right,Complex.conj_ofReal,hT u w]

lemma symmetric_central (S : Scale) (M : Cylinder) (h : ℝ) : Symmetric (central S M h) :=
  (((symmetric_square _).add ((symmetric_square _).scale _)).add
    (symmetric_square _)).add ((symmetric_square _).scale _)

lemma Valid.symm_entry (d : Valid M h) (S : Scale) (i j : Axis) (u w : graph S.A) :
    ⟪entry S (correction S M h i j) i j u,w⟫_ℂ =
    ⟪u,entry S (correction S M h j i) j i w⟫_ℂ := by
  rw [entry_pair,corrected_symm S M h j i,← (d.corrected S i j).good.symm]
  exact ContinuousLinearMap.adjoint_inner_left _ _ _

lemma Valid.symm_patch (d : Valid M h) (S : Scale) : Symmetric (patch S M h) := by
  intro u w
  simp only [patch,sum_apply,sum_inner,inner_sum,d.symm_entry S]
  rw [Finset.sum_comm]

lemma Valid.symm (d : Valid M h) (S : Scale) (m : ℕ) : Symmetric (operator S M h m) :=
  symm_plus ((symmetric_central S M h).add (d.symm_patch S)) _


end Corner.Strip
