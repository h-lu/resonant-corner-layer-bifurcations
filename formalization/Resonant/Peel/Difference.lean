module
public import Resonant.Peel.Symbols

@[expose] public noncomputable section
namespace Corner.Peel
open Set Filter Topology Metric MeasureTheory TopologicalSpace Strip Band Shear Asymptotics
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {F G : Strip.Field} {f g a : Line} {v : Normal} {M : Cylinder} {S : Meridian.Scale}
  {k j i n m : ℕ} {r h s t z x y b C : ℝ} {u w e d : Point → ℝ}
  {I J : Axis} {p : Plane} {q : Point} {A : ℕ → Strip.Field} {l : ℤ}
  {d₁ : Data 2} {D : Set (Corner.E 2)} {U : Family 2}
open Envelope
variable {Y : Coeff 2}


lemma base_term (hd : Geometry d₁) (hD : Label d₁ D) (hm : PlaneModel v d₁ D M)
    (hy : Corner.Expansion v d₁ d₁.surface U Y) (q : Point) :
    M.a q.p.2 ^ 2 * profile M Y 0 q.p = 2*v.lower q.p.1 := by
  have hx : M.γ q.p.2 ∈ d₁.surface := hD.1 (hm.2.2.2.1 ▸ mem_range_self _)
  have hp := (Strip.frame hm.1).pos q.p.2
  change M.a q.p.2 ^ 2 * (2 * Y 0 (M.γ q.p.2) (stretch M q)) = _
  rw [hy.1 _ hx,on_plane hd hD hm]
  field_simp

lemma difference (hv : Calibrated v) (hd : Geometry d₁) (hD : Label d₁ D)
    (hm : PlaneModel v d₁ D M) :
    Jet (fun q => FormSpeed.difference v M q.h q.p) := by
  obtain ⟨U,Y,hs,hy,ha⟩ := potential_data hv hd hD hm
  have hp := Jet.series (source hD hm hs hy ha)
  have H := Strip.frame hm.1
  have hA := Jet.core (a := M.a) ⟨H.sm,H.per⟩
  apply ((hA.mul hA).mul (hp.sub (.fixed (ha 0)))).congr
  filter_upwards with q
  rw [FormSpeed.difference,← base_term hd hD hm hy q,v_eq H,zz_eq H hm.2.1,scaled]
  ring


end Corner.Peel
