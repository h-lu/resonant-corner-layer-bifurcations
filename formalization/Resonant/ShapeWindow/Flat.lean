module
public import Resonant.ShapeWindow.Control

@[expose] public noncomputable section
namespace Corner.ShapeWindow
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Outside ShapeAngle TubeChart ShapeDefect ShapeLimit
variable {v : Normal} {P : Revolution} {K : Set ℝ} {S : ℕ → ShapeODE.Profile}
    {d : Data 3} {Λ : Set (E 3)} {U : Family 3} {A : Coeff 3} {g : Placement}
    {a b s t h r ρ x φ z C : ℝ} {i j k l : ℕ} {M : Cylinder}
    {θ : Line} {α : ℕ → ℝ}
open ShapePlace
open JetPull (Slot)
open ShapeTail ShapeSum Away Mixed JetPull
variable {n m : ℕ}
variable {ι : Type} {R : Regime ι} {p : ι → Space} {u : ι → Slot}

def discrepancy (P : Revolution) (ρ : ℝ) (S : ℕ → ShapeODE.Profile) (θ : Line)
    (α : ℕ → ℝ) (d : Data 3) (g : Placement) (U : Family 3) (R : Regime ι) :=
  signal P ρ S θ α R -
    field d U (Function.uncurry (foot P ρ g)) (radius P ρ) R

structure Agreement (v : Normal) (P : Revolution) (K : Set ℝ) (ρ : ℝ)
    (S : ℕ → ShapeODE.Profile) (θ : Line) (α : ℕ → ℝ)
    (d : Data 3) (g : Placement) (Λ : Set (E 3)) (U : Family 3) : Prop where
  cal : Calibrated v
  place : Realization P ρ d g
  label : Label d Λ
  covers : torus P ρ g ⊆ Λ
  ref : Reference v d Λ U
  choice : Selection P K S θ α
  profile : Profiles v P S
  sub : K ⊆ P.I
  mem : ρ ∈ K

namespace Agreement
variable (H : Agreement v P K ρ S θ α d g Λ U)
include H

lemma negligible (ht : Tube R u) :
    Negligible R (fun i => ((0:ℝ),u i)) (discrepancy P ρ S θ α d g U R) := by
  intro p hp J
  have W := ht.near hp
  obtain ⟨n,hn⟩ := W.power J
  have hb := ShapeTail.physical H.cal H.place H.label H.covers H.ref
    H.choice H.profile H.sub H.mem n
  filter_upwards [hn,W.short H.place.panel.scale H.place.panel.cyc,
    W.down.eventually hb,wide W] with i hi hs hv hw
  exact (hv _ hw (p i).2.2.1 (p i).2.2.2 hs).trans hi

theorem upgrade (ht : Tube R u) (n : ℕ) :
    Path R (fun i => ((0:ℝ),u i)) true n (discrepancy P ρ S θ α d g U R) := by
  have hu := H.place.panel.controlled H.cal H.place.geom H.place.label H.label H.ref ht
  have hv := controlled H.choice H.profile H.place.family H.sub H.mem ht
  exact JetPull.upgrade (fun p hp k => (hv p hp k).sub (hu p hp k)) (H.negligible ht) n

end Agreement

end Corner.ShapeWindow
