module
public import Resonant.SlowEnergy.Absorb

@[expose] public noncomputable section
namespace Corner.SlowEnergy
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Quartic
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g w u e : Wave} {a b x y h c r t C A B ε δ ρ η γ z : ℝ} {n m j i k l : ℕ}
  {S : Scale} {σ τ : Bool} {α β : ℂ}
open Strip
open Rungs (Ground weight_nn)
open Words (cell comm slope)
variable {I J : Axis} {F G : Strip.Field} {q s D : ℝ} {p : Plane}

def cap (v : Normal) (S : Scale) (M : Cylinder) :=
  max 1 (max (charge v S) ((2+charge v S)/M.ρ))

def factor (v : Normal) (S : Scale) (M : Cylinder) (h : ℝ) := cap v S M * speed h

lemma cap_ge (v : Normal) (S : Scale) (M : Cylinder) : 1 ≤ cap v S M :=
  le_max_left .. 

lemma factor_ge (v : Normal) (S : Scale) (M : Cylinder) (hq : 0 < root h)
    (hb : root h ≤ 1) : cap v S M ≤ factor v S M h :=
  le_mul_of_one_le_right (zero_le_one.trans (cap_ge ..)) (speed_ge hq hb)

def Stage (v : Normal) (S : Scale) (M : Cylinder) (h : ℝ) (n : ℕ) :=
  ∀ m u, u ∈ SlowSpan.sector v M h m →
    waveNorm (angle n u) ≤ factor v S M h ^ n * waveNorm u ∧
      ∀ i < n, size S M h (angle i u) ≤ factor v S M h ^ n * waveNorm u

lemma start (v : Normal) (S : Scale) (M : Cylinder) (h : ℝ) : Stage v S M h 0 := by
  intro m u hu
  rw [pow_zero,one_mul]
  exact ⟨le_rfl,fun i hi => (Nat.not_lt_zero i hi).elim⟩

structure Ready (v : Normal) (S : Scale) (M : Cylinder) (h : ℝ) (n : ℕ) : Prop where
  cal : Calibrated v
  smooth : ModelSmooth M
  valid : Strip.Valid M h
  low : S.L.potential = v.lower
  thin : Thin S M h n
  price : 2^n * SlowEnergy.price M * root h^9 ≤ root h^8
  root_pos : 0 < root h
  root_le : root h ≤ 1
  small : root h^8 ≤ 1/4

namespace Ready
variable (H : Ready v S M h n) (E : Stage v S M h n) (hu : u ∈ SlowSpan.sector v M h m)
include H

lemma ge : 1 ≤ factor v S M h :=
  (cap_ge ..).trans (factor_ge _ _ _ H.root_pos H.root_le)

include E hu

lemma test (D : ℝ) (hd : D = factor v S M h^n * waveNorm u) :
    (free v S M h (angle n u) (angle n u)).re ≤
      root h^8 * (D+(D+size S M h (angle n u))) * size S M h (angle n u) := by
  obtain ⟨f,hf,hb,he⟩ := SlowSpan.equation H.valid H.low hu
  have hp : 0 ≤ factor v S M h ^ n := pow_nonneg (zero_le_one.trans H.ge) _
  have ht : 0 ≤ D := (mul_nonneg hp (wave_nonneg _)).trans_eq hd.symm
  refine diagonal H.cal H.low H.smooth H.valid H.thin H.price
    (SlowSpan.rapid hu) (SlowSpan.rapid hf) he ?_ ?_
  · intro i hi
    rcases hi.eq_or_lt with rfl|hi
    · exact le_add_of_nonneg_left ht
    exact (((E _ _ hu).2 i hi).trans_eq hd.symm).trans (le_add_of_nonneg_right (size_nn ..))
  rw [hd,mul_left_comm]
  apply (E _ _ hf).1.trans
  have hh : h ≤ root h^8 := (root_power H.valid.hp.le).symm.trans_le
    (pow_le_pow_of_le_one H.root_pos.le H.root_le (by decide))
  exact mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_right hh (wave_nonneg _))) hp
end Ready

end Corner.SlowEnergy
