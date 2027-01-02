module
public import Resonant.PacketBounds.Multiplier

@[expose] public noncomputable section
namespace Corner.PacketBounds
open Set Filter Topology MeasureTheory Meridian Away ModelTail
open scoped Classical ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {r k n N : ℕ} {v : Normal} {M : Fin r → Cylinder} {h a b t l s c C : ℝ}
  {A : Set ℝ} {e : Fin k → Packet r} {u w y z : Packet r} {x : Corner.E k}
  {S : Scale} {P : Packets.System v M h} {j : Fin r} {m : ℤ}
  {f g : Wave} {ι κ : Type} {R : Regime ι} {T : Regime κ} {σ : κ → ι}
  {U W Y : ι → Packet r} {B K : ι → ℝ} {F G : ι → Wave}
open Packets
open RankOne
open GraphBounds
variable {Λ : ι → ℝ} {E₀ : ι → Fin k → Packet r} {X : ι → Corner.E k}
variable {D : Cylinder} {V : Strip.Field} {p : Strip.Plane}


lemma Tame.convolve (hu : Tame R M U) (j : Fin r) :
    Local (degrees R) (fun p => convolution (U p.1 j) p.2) := by
  obtain ⟨C,hC,hb⟩ := hu.bound
  let T := degrees (degrees R)
  have ht : Tendsto (fun p : (ι × ℤ) × ℤ => p.1.1) T.l R.l :=
    (first R).comp (first (degrees R))
  have h₁ : Local T (fun p => U p.1.1 j p.2) := local_pull (T := T)
    (hu.localize j) (into (T := T) ht Prod.snd) (fun _ => rfl)
  have h₂ : Local T (fun p => U p.1.1 j (p.1.2-p.2)) := local_pull (T := T)
    (hu.localize j) (into (T := T) ht (fun p => p.1.2-p.2)) (fun _ => rfl)
  refine (local_sum (J := fun p => frequencies (R.h p.1) C)
    (h₁.product h₂.toJets) (count (degrees R) hC)).congr ?_
  apply degrees_iff.mpr
  filter_upwards [hb,R.pos] with i hi hp m
  funext z x
  simp only [Packets.convolution,Finset.sum_apply,Pi.mul_apply]
  exact tsum_eq_sum fun d hd => by simp [hi.off hp j hd]

theorem Control.square (H : Control v M S) (hu : Tame R M U) :
    Tame R M (fun i => packetSquare M (R.h i) (U i)) := by
  obtain ⟨C,hC,hb⟩ := hu.bound
  refine ⟨?_,⟨C+C,add_nonneg hC hC,?_⟩,fun j => multiplied (H.models j) (hu.convolve j)⟩
  · filter_upwards [hu.real,H.ranges R] with i hi hd
    exact square_real (fun j => (hd j).valid) hi
  filter_upwards [hb,R.pos] with i hi hp
  exact hi.square hp.le M

lemma Tame.project (he : ∀ j, Tame R M (fun i => E₀ i j)) (hu : Tame R M U)
    (S : Scale) : Tame R M (fun i => Packets.project (E₀ i) (U i)) :=
  hu.sub (Tame.combine (X := fun i => coords (E₀ i) (U i)) he (fun j => (he j).pair hu S))

lemma Tame.coords (he : ∀ j, Tame R M (fun i => E₀ i j)) (hu : Tame R M U)
    (S : Scale) (j : Fin k) :
    Cost R false (fun i => Packets.coords (E₀ i) (U i) j) := (he j).pair hu S

end Corner.PacketBounds
