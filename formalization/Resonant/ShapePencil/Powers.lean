module
public import Resonant.ShapePencil.Acts

@[expose] public noncomputable section
namespace Corner.ShapePencil
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 460000
open ShapeODE (Profile Sector Growing Plane)
open ShapePulse (Light)
variable {v : Normal} {P : Revolution} {K I : Set ℝ}
  {a b h t x z r s c C ρ ε δ k : ℝ} {l m n j i : ℕ} {p q : Plane}
  {F G U V : Profile} {X Y : ℝ → Line} {m₀ m₁ : ℤ}
  {A B D W T : Plane → Wave} {d e : Plane → ℂ} {α β : ℂ} {f g w u : Wave}
open ShapeAmp Ripple ShapeFlow
open Harmonics.Amplitude (color)
open Strip (Axis)
open Pencil (Clean)
variable {L Q : ShapeAmp.Action} {a₀ b₀ : Axis}

abbrev Entries := Axis → Axis → ℕ → Profile

structure Table (I : Set ℝ) (Z : Entries) : Prop where
  openSet : IsOpen I
  pos : ∀ ρ ∈ I, 0 < ρ
  reg : ∀ i j n, ∃ m, Growing I m (Z i j n)

variable {Z : Entries}

def vel (p : Plane) : ℂ := Complex.I * mom p / (p.1:ℂ)
def velocity (p : Plane) : ℂ := link p * mom p

def front : Axis → ShapeAmp.Action :=
  ![fun _ f => f,fun _ => dz,fun p f => vel p • f]

def back : Axis → ShapeAmp.Action := ![0,0,fun _ => dx]

def product (Z : Entries) (U : Axis → ShapeAmp.Action) (i : Axis) (n : ℕ) : ShapeAmp.Action :=
  ∑ j, fun p f => U j p f * field (Z i j n) p

def row (Z : Entries) (i : Axis) : ℕ → ShapeAmp.Action
  | 0 => product Z front i 0
  | n+1 => product Z front i (n+1) + product Z back i n

def divisor (p : Plane) (G : Axis → Wave) : Wave :=
  G 0 - dz (G 1) - vel p • G 2

def main (Z : Entries) (n : ℕ) (p : Plane) (f : Wave) :=
  divisor p (fun i => row Z i n p f)

def rear (Z : Entries) (n : ℕ) (p : Plane) (f : Wave) :=
  dx (row Z 2 n p f)

def free : ℕ → ShapeAmp.Action
  | 0 => fun p f => -velocity p • dx f
  | 1 => fun p f => -((p.1:ℂ)^2) • dx (dx f)
  | _+2 => 0

def powers (Z : Entries) : Powers
  | 0 => free 0 + main Z 0
  | n+1 => free (n+1) + main Z (n+1) - rear Z n

namespace Table
variable (H : Table I Z)
include H

lemma vel_ok : Scalar I vel := by
  unfold vel
  simp only [div_eq_mul_inv]
  exact ((Scalar.const Complex.I).mul (ShapeFlow.reg I)).mul ((Scalar.rho I).inv
    (fun _ hp => Complex.ofReal_ne_zero.mpr (H.pos _ hp.1).ne'))

lemma front_ok (i : Axis) : Acts I (front i) := by
  fin_cases i
  · exact Acts.identity I
  · exact Acts.normal H.openSet
  exact Acts.times H.vel_ok (.identity I)

lemma back_ok (i : Axis) : Acts I (back i) := by
  fin_cases i
  · exact Acts.zero I
  · exact Acts.zero I
  exact Acts.angle H.openSet

lemma product_ok {U : Axis → ShapeAmp.Action} (hU : ∀ i, Acts I (U i))
    (i : Axis) (n : ℕ) : Acts I (product Z U i n) := by
  refine Acts.sum _ fun j _ => ?_
  obtain ⟨_,hg⟩ := H.reg i j n
  exact (Acts.symbol H.openSet hg).comp (hU j)

lemma row_ok (i : Axis) (n : ℕ) : Acts I (row Z i n) := by
  cases n with
  | zero => exact H.product_ok H.front_ok _ _
  | succ n => exact (H.product_ok H.front_ok _ _).plus (H.product_ok H.back_ok _ _)

lemma main_ok (n : ℕ) : Acts I (main Z n) :=
  ((H.row_ok 0 n).minus ((Acts.normal H.openSet).comp (H.row_ok 1 n))).minus
    (.times H.vel_ok (H.row_ok 2 n))

lemma rear_ok (n : ℕ) : Acts I (rear Z n) :=
  (Acts.angle H.openSet).comp (H.row_ok 2 n)

lemma free_ok (n : ℕ) : Acts I (free n) := by
  match n with
  | 0 => exact Acts.times ((link_smooth I).mul (ShapeFlow.reg I)).neg (Acts.angle H.openSet)
  | 1 =>
    exact Acts.times (d := fun p => -((p.1:ℂ)^2))
      (fun p hp => ((Scalar.rho I p hp).pow 2).neg) ((Acts.angle H.openSet).comp (Acts.angle H.openSet))
  | _+2 => exact Acts.zero I

lemma powers_ok (n : ℕ) : Acts I (powers Z n) := by
  cases n with
  | zero => exact (H.free_ok _).plus (H.main_ok _)
  | succ n => exact ((H.free_ok _).plus (H.main_ok _)).minus (H.rear_ok _)

end Table

end Corner.ShapePencil
