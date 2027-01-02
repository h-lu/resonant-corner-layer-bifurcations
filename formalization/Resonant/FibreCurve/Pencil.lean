module
public import Resonant.FibreCurve.Speed
public import Resonant.Peel.Metric
public import Resonant.Peel.Matrix
public import Resonant.Pencil.Plane
public import Resonant.Compass.Laws
public import Resonant.WaveGram.Plane

@[expose] public noncomputable section

-- Fibre-weighted version of Resonant.Peel.Metric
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

lemma axial_raw (hv : Calibrated v) (hd : Geometry d₁) (hD : Label d₁ D)
    (hm : AxialPlaneModel v d₁ D M) (i j : Axis) :
    Jet (fun q => FormSpeed.raw v M i j q.h q.p) := by
  have H := Strip.frame hm.1
  have hn := ((normal H i).mul (normal H j)).sub
    (Jet.const (Strip.normal i * Strip.normal j))
  have ha := (((Jet.slide (xx_smooth H)).mul (row H i)).mul (row H j)).sub
    (Jet.const (M.ρ^2*tangent i*tangent j))
  have hv' := ((axial_difference hv hd hD hm).mul (Jet.const (val i))).mul (Jet.const (val j))
  exact (hn.add ha).add hv'
end Corner.Peel

-- Fibre-weighted version of Resonant.Peel.Matrix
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

lemma axial_entry (hv : Calibrated v) (hd : Geometry d₁) (hD : Label d₁ D)
    (hm : AxialPlaneModel v d₁ D M) (hs : S.L.potential = v.lower) (i j : Axis) :
    ∃ A, Entry S M i j A := by
  have ht : Jet (fun q => Band.change v M q i j) :=
    (axial_raw hv hd hD hm i j).congr (Eventually.of_forall fun q =>
      (FormSpeed.raw_eq (Strip.frame hm.1) hm.2.1 v i j q).symm)
  obtain ⟨w,A,hA,h₁,h₂⟩ := ht.leading (F := fun p => Shear.leading M p i j)
    (Shear.axial_matrix_lin hv hd hD hm i j)
  refine ⟨A,hA.reg,h₁,fun n => Shear.local_error ?_ ?_⟩
  · obtain ⟨e,he,h₃⟩ := hA.rem n
    have hc := Shear.Poly.bdd (Band.cutoff (Strip.frame hm.1))
    refine ⟨_,hc.mul he,?_⟩
    filter_upwards [Band.pos,h₂,h₃] with q hp hq heq
    rw [divided,Shear.restore hs M q i j hp,hq,heq,sub_eq_iff_eq_add,div_eq_iff hp.ne']
    unfold sample trunc
    ring
  filter_upwards [Strip.valid hm.1] with h ha p hp
  rw [divided,Shear.outside ha S hp i j,ha.off (le_of_not_ge hp),zero_div,zero_mul,sub_zero]

theorem axial_table (hv : Calibrated v) (hd : Geometry d₁) (hD : Label d₁ D)
    (hm : AxialPlaneModel v d₁ D M) (hs : S.L.potential = v.lower) :
    ∃ Z, Table S M Z := by
  choose Z hZ using axial_entry hv hd hD hm hs
  exact ⟨Z,hZ⟩
end Corner.Peel

-- Fibre-weighted version of Resonant.Pencil.Plane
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

theorem axial_plane (hv : Calibrated v) (hd : Geometry d₁) (hD : Label d₁ D₁)
    (hm : AxialPlaneModel v d₁ D₁ M) (hs : S.L.potential = v.lower) :
    ∃ Z A e, Development v M S Z A e := by
  obtain ⟨Z,hZ⟩ := Peel.axial_table hv hd hD hm hs
  have hf := Envelope.axial_first_symbol hv hd hD hm
  obtain ⟨U,V,hc⟩ := Envelope.corrections hv hm.1 hf
  obtain ⟨A,e,h⟩ := (system hv hm.1 hf hc hZ).all
  exact ⟨Z,A,e,hv,hm.1,hs,hc.beta,hZ,h⟩
end Corner.Pencil

-- Fibre-weighted version of Resonant.Compass.Laws
namespace Corner.Compass
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Quartic Doublet
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {P : Problem S} {R : Resolution P}
  {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling} {p : PhaseFamily}
  {k i j n m : ℕ} {a b c h s t C K r ε : ℝ} {σ τ : Bool}
  {u w f g e d ξ ζ : Wave} {α β γ μ : ℂ} {Y Z : H}
  {d₁ : Data 2} {D : Set (E 2)}

lemma axial_ready (hv : Calibrated v) (hd : Geometry d₁) (hD : Label d₁ D)
    (hm : AxialPlaneModel v d₁ D M) (hl : Enumerates v M L) :
    ∃ S ψ c C, Ready v M S L ψ c C := by
  obtain ⟨S,hs⟩ := Meridian.scale hv.lower
  obtain ⟨c,hc,C,hC,A,hA,h⟩ := FormSpeed.axial_common hv hd hD hm hl hs
  obtain ⟨U,V,hβ⟩ := Envelope.axial_plane hv hd hD hm
  obtain ⟨ψ,hψ⟩ := choose hv hβ.beta S L c C
  obtain ⟨ε,hε,hi⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (h.and (OpTime.regular hm.1))
  refine ⟨S,ψ,c,C,hs,hc,hC,h.mono (fun _ ha => ⟨ha.1,hψ _ ha.1⟩),
    max C A,hC.trans_le (le_max_left _ _),ε,hε,FormSpeed.together hv ?_ (fun _ hx => (hi hx).2),?_⟩
  · intro t ht
    obtain ⟨⟨hb,hg⟩,_⟩ := hi ht
    exact ⟨FormSpeed.lift_law (hb.toFine.law hv) (le_max_left _ _),
      FormSpeed.lift_form hg (le_max_right _ _) ht.1⟩
  · intro t ht n m hn
    exact traveling hm.2.1 hβ.beta (hψ t (hi ht).1.1) hn
end Corner.Compass

-- Fibre-weighted version of Resonant.WaveGram.Plane
namespace Corner.WaveGram
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open Harmonics Ripple Pencil TransportFlow
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {Z : Peel.Entries} {A : RaySeries.Terms} {e : RaySeries.Shifts} {P : RaySeries.Powers}
  {B D : ℝ → Wave} {Q : Action} {i j n m l : ℕ} {h k C b t a z x : ℝ}
  {f g u w : Wave} {q : Window v M} {X Y : Window v M → Wave}
  {d r : Window v M → ℂ} {I J : Axis} {α β : ℂ}
open Truncated FluxSeries
variable {F G : ℕ → Wave} {U V : ℕ → ℕ → Window v M → ℂ}
variable {c : ℝ} {d₁ : Data 2} {D₁ : Set (Corner.E 2)}

theorem axial_plane (hv : Calibrated v) (hd : Geometry d₁) (hD : Label d₁ D₁)
    (hm : AxialPlaneModel v d₁ D₁ M) (hl : Enumerates v M L) :
    ∃ S ψ c C A, Approximation v M S L ψ c C A := by
  obtain ⟨S,ψ,c,C,hr⟩ := Compass.axial_ready hv hd hD hm hl
  obtain ⟨Z,A,e,H⟩ := Pencil.axial_plane hv hd hD hm hr.scale
  have ht := sequence H hr
  exact ⟨S,ψ,c,C,A,hr,H.beta,H.series.ground,H.series.amp,
    ht.splitting hv hm.1 hm.2.1 hr,fun j hj =>
      (ht.both hv hm.1 hr j hj).mono fun _ h n hn => (h n hn).2⟩
end Corner.WaveGram
