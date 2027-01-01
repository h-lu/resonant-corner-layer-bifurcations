module
public import Resonant.Strip.Matrix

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


def pair (r : Row) (u : Triple) := ∑ i, (r i:ℂ)*u i
def polar (Q : Matrix) (u w : Triple) := ∑ i, ∑ j, (Q i j:ℂ) * sesq (u i) (w j)

lemma polar_add (u w : Triple) (P Q : Matrix) :
    polar (P+Q) u w = polar P u w + polar Q u w := by
  simp only [polar,Pi.add_apply,Complex.ofReal_add,add_mul,Finset.sum_add_distrib]

lemma polar_outer (u w : Triple) (a : ℝ) (r : Row) :
    polar (outer a r) u w = (a:ℂ) * sesq (pair r u) (pair r w) := by
  simp only [polar,pair,outer,sesq,star_sum,star_mul,Complex.star_def,Complex.conj_ofReal,
    Complex.ofReal_mul,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma pair_val (u : Triple) : pair val u = u 0 := by simp [pair,Fin.sum_univ_three,val]
lemma pair_normal (u : Triple) : pair normal u = u 1 := by simp [pair,Fin.sum_univ_three,normal]
lemma pair_tangent (u : Triple) : pair tangent u = u 2 := by simp [pair,Fin.sum_univ_three,tangent]

lemma pair_z (u : Triple) (M : Cylinder) (h : ℝ) (p : Plane) :
    pair (dZ M h p) u = u 1 - (rateZ M h p:ℂ)*u 0 := by
  simp [pair,Fin.sum_univ_three,dZ]
  ring

lemma pair_x (u : Triple) (M : Cylinder) (h : ℝ) (p : Plane) :
    pair (dX M h p) u = u 2 - (drift M p:ℂ)*u 1 - (rateX M h p:ℂ)*u 0 := by
  simp [pair,Fin.sum_univ_three,dX]
  ring

lemma polar_flat (S : Scale) (M : Cylinder) (h : ℝ) (p : Plane) (u w : Triple) :
    polar (flat S M h p) u w = sesq (u 1) (w 1) + ((h*M.ρ)^2:ℝ)*sesq (u 2) (w 2) +
      (linear S p:ℂ)*sesq (u 0) (w 0) := by
  simp only [flat,polar_add,polar_outer,pair_val,pair_normal,pair_tangent,Complex.ofReal_one,one_mul]

lemma polar_curved (M : Cylinder) (h : ℝ) (p : Plane) (u w : Triple) :
    polar (curved M h p) u w =
      (fZ M h p:ℂ)*sesq (pair (dZ M h p) u) (pair (dZ M h p) w) +
      (fX M h p:ℂ)*sesq (pair (dX M h p) u) (pair (dX M h p) w) +
      (fV M h p:ℂ)*sesq (u 0) (w 0) := by
  simp only [curved,polar_add,polar_outer,pair_val]

def delta (S : Scale) (M : Cylinder) (h : ℝ) (p : Plane) : Matrix :=
  fun i j => correction S M h i j p

lemma polar_delta (S : Scale) (M : Cylinder) (h : ℝ) (p : Plane) (u w : Triple) :
    polar (delta S M h p) u w = (switch M h p.1:ℂ) *
      (polar (curved M h p) u w - polar (flat S M h p) u w) := by
  simp only [polar,delta,correction,mask,Complex.ofReal_mul,Complex.ofReal_sub,
    mul_sub,sub_mul,Finset.sum_sub_distrib,Finset.mul_sum,mul_assoc]


end Corner.Strip
