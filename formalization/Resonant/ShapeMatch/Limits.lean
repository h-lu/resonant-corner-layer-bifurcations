module
public import Resonant.ShapeMatch.Along

@[expose] public noncomputable section
namespace Corner.ShapeMatch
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
open ShapeLap
open ShapeTaylor (trunc trunc_at trunc_next trunc_zero)
variable {W V T : ℝ → Line} {u : Line} {p : Slot}

namespace Step
variable (H : Step v P ρ d g Λ U A S j)
include H

lemma normal (s x φ : ℝ) (k : ℕ) :
    Limit j (fun h => iteratedDeriv k (fun t => values P ρ d g U h t x φ) s -
      iteratedDeriv k (fun t => approx S j ρ h t x) s)
      (iteratedDeriv k (difference P ρ g A S j x φ) s) :=
  H.along (ξ := fun t => (t,x,φ)) (contDiffAt_id.prodMk contDiffAt_const)
    (ShapeTrace.normal H.expanded (H.placement.surface x φ) j k s)

lemma first (s x φ : ℝ) :
    ∃ l, Limit j (fun h => (actual P ρ d g U s x φ).x h - (predicted P ρ S j s x).x h) l := by
  have ht := (H.placement.meridian φ).first_limit H.placement.geom H.ref H.expanded j s x
  have hh := H.along (ξ := fun t => (s,t,φ)) (t := x) (k := 1)
    (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const)) (by
      simp only [iteratedDeriv_one]
      exact ht)
  simp only [iteratedDeriv_one] at hh
  exact ⟨_,hh⟩

lemma second (s x φ : ℝ) :
    ∃ l, Limit j (fun h => (actual P ρ d g U s x φ).xx h - (predicted P ρ S j s x).xx h) l :=
  ⟨_,H.along (ξ := fun t => (s,t,φ)) (t := x) (k := 2)
    (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))
    ((H.placement.meridian φ).second_limit H.placement.geom H.ref H.expanded j s x)⟩

lemma azimuth (s x φ : ℝ) :
    ∃ l, Limit j (fun h => (actual P ρ d g U s x φ).φφ h - (predicted P ρ S j s x).φφ h) l := by
  have hh := H.along (ξ := fun t => (s,x,t)) (t := φ) (k := 2)
    (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))
    ((H.placement.circle x).second_limit H.placement.geom H.ref H.expanded j s φ)
  simp only [iteratedDeriv_const,OfNat.ofNat_ne_zero,ite_false] at hh
  exact ⟨_,hh⟩

lemma value (hl : Label d Λ) (hi : torus P ρ g ⊆ Λ) (s x φ : ℝ) :
    Tendsto (actual P ρ d g U s x φ).w small (𝓝 (ShapeODE.lead v P (ρ,x) s)) := by
  have hy := H.placement.surface x φ
  have hh := Locality.coefficient H.expanded 0 hy tendsto_const_nhds
    (tendsto_const_nhds (x := s)) (Eventually.of_forall fun _ => hy)
    (tendsto_id : Tendsto id small small)
  rw [H.expanded.1 _ hy,H.placement.eq_lower hl hi v] at hh
  simp only [Locality.cutoff,Finset.range_zero,Finset.sum_empty,sub_zero,pow_zero,div_one] at hh
  exact hh
end Step

end Corner.ShapeMatch
