module
public import Resonant.RankOne.Scale
public import Resonant.Quadratic.Scale

@[expose] public noncomputable section
namespace Corner.RankOne
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 320000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open Physical Nonlinear Folds Reduce Crossing Away Isolate
variable {B : Base N} {f g φ ψ : Field N} {u v w p q z : X B} {U F : Family N}
    {a b c k t ε : ℝ} {i j n : ℕ} {b₀ : Line} {V₀ : ℝ → X B}
variable {ι : Type} {R : Regime ι} {H : ℕ → ℝ} {τ : ι → ℝ} {L A₀ : ℝ}
   {I : ι → ℕ} {V₁ P₁ Q₁ W₁ : ι → X B} {α β κ : ι → ℝ} {flat : Bool}

open Quadratic
variable {s x : ℝ} {T : Operator B}

def drive (T : Operator B) (v e : X B) (x : ℝ) := x • v - T e
def wave (s : ℝ) (T : Operator B) (v e : X B) (x : ℝ) := answer s T (drive T v e x)
def correction (s : ℝ) (T : Operator B) (v e : X B) (x : ℝ) := wave s T v e x - x • v
def scalar (b : ℝ) (v e w : X B) (x : ℝ) := b*x + pair B v (e + w^2)

variable {e : X B}

def FixedGraph (T : Operator B) (v e : X B) (x : ℝ) (w : X B) :=
  w + T (w^2) = drive T v e x

lemma solves_graph (hg : Good s T (drive T v e x)) :
    FixedGraph T v e x (wave s T v e x) := hg.solves

lemma fixed_iff : FixedGraph T v e x w ↔ w - x • v = T (-(e+w^2)) := by
  rw [FixedGraph,drive,map_neg,map_add]
  constructor <;> intro h <;> linear_combination (norm := module) h

lemma LineAt.mode (m : LineAt h p b v r) (hp : p = pot (h^3) u) :
    Acts h u v (b • v) :=
  (fixed_acts m.time ..).mp (hp ▸ m.line.mode.fixed)

lemma LineAt.amplitude (m : LineAt h p b v r)
    (hg : FixedGraph (right h p b v) v e x w) :
    pair B v w = x := by
  have he := congrArg (pair B v) (fixed_iff.mp hg)
  rwa [m.orth,map_sub,map_smul,smul_eq_mul,m.unit,mul_one,sub_eq_zero] at he

lemma LineAt.projected (m : LineAt h p b v r) (hp : p = pot (h^3) u)
    (hg : FixedGraph (right h p b v) v e x w) :
    Acts h u w (scalar b v e w x • v - (e+w^2)) := by
  have hc := m.equation hp (-(e+w^2))
  rw [← fixed_iff.mp hg] at hc
  have hh := hc.add ((m.mode hp).smul x)
  rw [sub_add_cancel,remove_apply,map_neg,neg_smul,sub_neg_eq_add,smul_smul] at hh
  rw [scalar,add_smul,mul_comm b]
  convert hh using 1
  abel

lemma LineAt.back (m : LineAt h p b v r) (hp : p = pot (h^3) u)
    (he : Acts h u w (-(e + w^2))) :
    FixedGraph (right h p b v) v e (pair B v w) w ∧
      scalar b v e w (pair B v w) = 0 := by
  have hi := m.mode hp
  have hk := hi.symm he m.time
  rw [map_smul,smul_apply,smul_eq_mul] at hk
  refine ⟨fixed_iff.mpr (m.identify hp (residual_orth m.unit w) ?_),?_⟩
  · have ht := he.sub (hi.smul (pair B v w))
    rw [smul_smul,mul_comm _ b,hk] at ht
    exact ht
  rw [scalar,hk,map_neg,neg_add_cancel]

end Corner.RankOne
