module
public import Resonant.FibreSite.Along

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

namespace Step
variable (H : Step v P ρ d l R U A S j)
include H

lemma normal (s x φ : ℝ) (k : ℕ) :
    Limit j (fun h => iteratedDeriv k (fun t => values P ρ d place (sectionValue 2 l U) h t x φ) s -
      iteratedDeriv k (fun t => approx S j ρ h t x) s)
      (iteratedDeriv k (difference P ρ l A S j x φ) s) :=
  H.along (ξ := fun t => (t,x,φ)) (contDiffAt_id.prodMk contDiffAt_const)
    (ShapeTrace.normal H.expanded (H.placement.on R x φ) j k s)

lemma first (s x φ : ℝ) :
    ∃ z, Limit j (fun h => (actual P ρ d l (sectionValue 2 l U) s x φ).x h - (predicted P ρ S j s x).x h) z := by
  have ht := (H.placement.meridian R φ).first_limit H.geom H.ref H.expanded j s x
  have hh := H.along (ξ := fun t => (s,t,φ)) (t := x) (k := 1)
    (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const)) (by
      simp only [iteratedDeriv_one]
      exact ht)
  simp only [iteratedDeriv_one] at hh
  exact ⟨_,hh⟩

lemma second (s x φ : ℝ) :
    ∃ z, Limit j (fun h => (actual P ρ d l (sectionValue 2 l U) s x φ).xx h - (predicted P ρ S j s x).xx h) z :=
  ⟨_,H.along (ξ := fun t => (s,t,φ)) (t := x) (k := 2)
    (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))
    ((H.placement.meridian R φ).second_limit H.geom H.ref H.expanded j s x)⟩

lemma azimuth (s x φ : ℝ) :
    ∃ z, Limit j (fun h => (actual P ρ d l (sectionValue 2 l U) s x φ).φφ h - (predicted P ρ S j s x).φφ h) z := by
  have hh := H.along (ξ := fun t => (s,x,t)) (t := φ) (k := 2)
    (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))
    ((H.placement.circle R x).second_limit H.geom H.ref H.expanded j s φ)
  simp only [iteratedDeriv_const,OfNat.ofNat_ne_zero,ite_false] at hh
  exact ⟨_,hh⟩

lemma value (s x φ : ℝ) :
    Tendsto (actual P ρ d l (sectionValue 2 l U) s x φ).w small (𝓝 (ShapeODE.lead v P (ρ,x) s)) := by
  have hy := H.placement.on R x φ
  have hh := Locality.coefficient H.expanded 0 hy tendsto_const_nhds
    (tendsto_const_nhds (x := s)) (Eventually.of_forall fun _ => hy)
    (tendsto_id : Tendsto id small small)
  rw [H.expanded.1 _ hy,H.placement.lead H.geom v] at hh
  simp only [Locality.cutoff,Finset.range_zero,Finset.sum_empty,sub_zero,pow_zero,div_one] at hh
  apply hh.congr'
  filter_upwards [enters H.placement s x φ] with h hm
  exact H.placement.section_at R U h s x φ hm
end Step

end Corner.FibreSite
