module
public import Resonant.Pencil.Start

@[expose] public noncomputable section
namespace Corner.Pencil
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Envelope Falloff
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {F G U V : ℝ → Line} {f g w u : Wave} {v : Normal} {M : Cylinder}
  {i j n m : ℕ} {k h a t z x b C : ℝ} {l : ℤ} {A B D : ℝ → Wave}
  {d e : ℝ → ℂ} {α β : ℂ} {r : Line}
open Harmonics Ripple
variable {P Q : ℝ → Wave → Wave} {q : Window v M} {W T : ℝ → Wave}
open Strip TransportFlow
variable {S : Scale} {Z : Peel.Entries} {I J : Axis} {Y : Strip.Field}
variable {d₁ : Data 2} {D₁ : Set (Corner.E 2)} {a₀ : RaySeries.Terms} {e₀ : RaySeries.Shifts}


structure Development (v : Normal) (M : Cylinder) (S : Scale) (Z : Peel.Entries)
    (A : RaySeries.Terms) (e : RaySeries.Shifts) : Prop where
  calibrated : Calibrated v
  model : ModelSmooth M
  scale : S.L.potential = v.lower
  beta : Envelope.Smooth (betaZero v M)
  table : Peel.Table S M Z
  series : RaySeries.Series v M (powers v M Z) A e

theorem plane (hv : Calibrated v) (hd : Geometry d₁) (hD : Label d₁ D₁)
    (hm : PlaneModel v d₁ D₁ M) (hs : S.L.potential = v.lower) :
    ∃ Z A e, Development v M S Z A e := by
  obtain ⟨Z,hZ⟩ := Peel.table hv hd hD hm hs
  have hf := Envelope.first_symbol hv hd hD hm
  obtain ⟨U,V,hc⟩ := Envelope.corrections hv hm.1 hf
  obtain ⟨A,e,h⟩ := (system hv hm.1 hf hc hZ).all
  exact ⟨Z,A,e,hv,hm.1,hs,hc.beta,hZ,h⟩


end Corner.Pencil
