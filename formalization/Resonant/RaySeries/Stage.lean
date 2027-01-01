module
public import Resonant.RaySeries.System

@[expose] public noncomputable section
namespace Corner.RaySeries
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Envelope Falloff
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {F G U V : ℝ → Line} {f g w u : Wave} {v : Normal} {M : Cylinder}
  {i j n m : ℕ} {k h a t z x b C : ℝ} {l : ℤ} {D B : ℝ → Wave}
  {d : ℝ → ℂ} {α β : ℂ} {r : Line}
open Harmonics Ripple TransportFlow Finset
variable {P : Powers} {A : Terms} {e : Shifts} {q : Window v M}


structure Stage where
  A : Terms
  e : Shifts
  B : ℝ → Wave
  amp : ∀ i, Amplitude (A i)
  scalar : ∀ i, Scalar (e i)
  incoming : Amplitude B

namespace Stage

variable (s : Stage)

def known (P : Powers) (n : ℕ) : ℝ → Wave :=
  ∑ i ∈ range n, fun k => reduced P s.e (i+1) k (s.A (n-i) k)

def forcing (v : Normal) (P : Powers) (n : ℕ) : ℝ → Wave :=
  -((fun k => P 0 k (s.B k)) + s.known P n + (fun k => P (n+1) k (Ripple.ground v)))

lemma forcing_ok (H : System v M P D) (n : ℕ) : Amplitude (s.forcing v P n) :=
  (((H.ops 0).apply s.incoming).add (Amplitude.sum (range n) fun i _ =>
    (reduced_op (H.ops (i+1)) (s.scalar _)).apply (s.amp (n-i)))).add
      ((H.ops (n+1)).apply (.base H.calibrated)) |>.neg

structure Step (v : Normal) (M : Cylinder) (P : Powers) (n : ℕ) (s s' : Stage) : Prop where
  same : ∀ i ≤ n, s'.A i = s.A i
  shifts : ∀ i ≤ n, s'.e i = s.e i
  preserve : ∀ k, radial v (s'.A (n+1) k) = radial v (s.B k)
  overlap : ∀ k, bracket (Ripple.ground v) (s'.A (n+1) k) = target s.A n k
  balance : ∀ q : Window v M, q.t = 1 →
    radial v (s'.B q.k) + P 0 q.k (s'.A (n+1) q.k) + s.known P n q.k +
      (P (n+1) q.k (Ripple.ground v) - s'.e (n+1) q.k • Ripple.ground v) = 0

lemma step (H : System v M P D) (n : ℕ) : ∃ s', Step v M P n s s' := by
  obtain ⟨T,W,d,hs,hh⟩ := H.lead.prescribe H.calibrated H.model (s.forcing_ok H n)
    s.incoming (regular_target s.amp n)
  let s' : Stage :=
    ⟨Function.update s.A (n+1) (s.B+T),Function.update s.e (n+1) d,W,
      fun i => by
        by_cases hi : i = n+1
        · rw [hi,Function.update_self]; exact s.incoming.add hs.along
        rw [Function.update_of_ne hi]; exact s.amp _,
      fun i => by
        by_cases hi : i = n+1
        · rw [hi,Function.update_self]; exact hs.energy
        rw [Function.update_of_ne hi]; exact s.scalar _,hs.next⟩
  have ha : s'.A (n+1) = s.B+T := Function.update_self ..
  have he : s'.e (n+1) = d := Function.update_self ..
  refine ⟨s',fun i hi => Function.update_of_ne (by omega : i ≠ n+1) ..,
    fun i hi => Function.update_of_ne (by omega : i ≠ n+1) ..,fun k => ?_,fun k => ?_,fun q hq => ?_⟩
  · rw [ha,Pi.add_apply,radial_add _ (s.incoming.rapid _) (hs.along.rapid _),hs.free,add_zero]
  · rw [ha]; exact hh _
  have h₁ := hs.equation q hq
  simp only [forcing,Pi.add_apply,Pi.neg_apply] at h₁
  rw [ha,he,Pi.add_apply,(H.ops 0).add (s.incoming.rapid _) (hs.along.rapid _)]
  have h₂ := eq_sub_of_add_eq (sub_eq_iff_eq_add.mp h₁)
  change radial v (W q.k) + _ + _ + _ = 0
  rw [h₂]
  abel

end Stage


end Corner.RaySeries
