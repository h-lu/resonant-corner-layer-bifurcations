module
public import Resonant.FibreSite.Layout
public import Resonant.FibreCurve.Components

@[expose] public noncomputable section
namespace Corner.FibreSite
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Outside ShapeAngle TubeChart ShapeDefect ShapeLimit ShapePlace
variable {v : Normal} {P : Revolution} {K : Set ℝ} {S : ℕ → ShapeODE.Profile}
    {d : Data 3} {D : Set (E 3)} {V : Family 3} {g : Placement}
    {a b s t h r ρ x φ z C : ℝ} {i j k l : ℕ} {M : Cylinder}
    {θ : Line} {α : ℕ → ℝ} {A : Coeff (3+l)} {U : Family (3+l)}
    {L : FibreJet.Drift P}
open JetPull (Slot)
variable {X : Slot → E 3} {F G : Slot → ℝ} {p : Slot} {f : Field 3}
open ShapeLap (sample values)
open ShapeMatch (approx predicted)
open ShapeTaylor (trunc trunc_at trunc_next trunc_zero)
open Rotation (ray section_eq)
open OrbitJet (sectionValue)
variable {R : ℝ}
variable {B : ShapeStrip.AxialBlock v P}

open FibreGauge (Warp Agrees)

theorem models (hv : Calibrated v) (H : Site P ρ l d) (hj : 1 ≤ l)
    (ha : Geometry (rotated d l R)) (hD : Label d D) (hn : D.Nonempty)
    (hu : Reference v (rotated d l R) (quotient 3 l ⁻¹' D) U)
    (hs : FibreJet.Profiles v (FibreJet.law H.family H.positive l) S)
    (hg : FibreShape.Good v P (FibreJet.corrected S (FibreJet.gauge P l)) l ρ) :
    ∃ W : Warp, Agrees l (tau '' D) W ∧
      @AxialData 3 W v d D (FibreGauge.corrected l (sectionValue 2 l U)) := by
  obtain rfl := H.whole hD hn
  obtain ⟨_,B,hb,hr,hd,W,hw,he⟩ := hg
  let _ := W
  refine ⟨W,fun _ h => hw _ (H.heights h),?_⟩
  exact axial_data (𝓜 := fun _ : Fin 1 => B.Y ρ) hv H.geom hD
    (TubeWeight.single hD (H.layout B) H.image_eq)
    (fun _ => sector hv H hj ha hu hs hb (interior_subset hr))
    (fun _ => ⟨_,_,ShapeExpansion.axial_waves hr,fun _ => hd,he⟩)

/-- The one remaining local existence problem, for either base dimension. -/
def Solver (v : Normal) (k l : ℕ) : Prop :=
  ∀ (d : Data (k+1)), Geometry d → HalfSpace d →
    ∀ R, Geometry (rotated d l R) → ∀ D, Label d D → D.Nonempty →
    ∀ U, Reference v (rotated d l R) (quotient (k+1) l ⁻¹' D) U →
    ∀ W : Warp, Agrees l (tau '' D) W →
    @AxialData (k+1) W v d D (FibreGauge.corrected l (sectionValue k l U)) →
    Rotary.Approx d l R U

lemma reduce {δ : Data (k+1)} (hv : Calibrated v) (hj : 1 ≤ l)
    (hd : Geometry δ) (hp : HalfSpace δ) (he : Rotary.Interior v δ l) : Lifted v δ l := by
  apply Rotary.lifted hv hd hp hj _ he
  intro r ha
  exact Rotary.index_of_comparison fun D hD _ U hu W hw =>
    lowComparison v hv _ ha D hD U hu W hw

theorem curves (hv : Calibrated v) (hj : 1 ≤ l) (he : Solver v 1 l) :
    ∀ δ : Data 2, Geometry δ → HalfSpace δ → Lifted v δ l := by
  intro δ hd hp
  apply reduce (k := 1) hv hj hd hp
  intro r ha D hD hn U hu
  obtain ⟨W,hw⟩ := FibreGauge.domain l hd hp
  let _ := W
  apply he δ hd hp r ha D hD hn U hu W
  · exact fun _ hx => hw _ (image_mono (fun _ h => (hD.1 h).1) hx)
  exact FibreCurve.models hv hd hp hj ha hD hu

theorem tori (hv : Calibrated v) (hj : 1 ≤ l) (he : Solver v 2 l) :
    ∀ P, TorusFamily P → FibreShape.Positive P → LiftShapes v P l := by
  intro P hf hp
  obtain ⟨S,hs,hg⟩ := FibreJet.full hv hf hp l
  refine ⟨_,hg,?_⟩
  intro ρ hρ d hd ht hi ha
  have H : Site P ρ l d := ⟨hf,hp,hρ.1,hd,ht,hi,ha⟩
  apply reduce (k := 2) hv hj hd ht
  intro r hr D hD hn U hu
  obtain ⟨W,hw,hm⟩ := models hv H hj hr hD hn hu hs hρ
  exact he d hd ht r hr D hD hn U hu W hw hm

end Corner.FibreSite
