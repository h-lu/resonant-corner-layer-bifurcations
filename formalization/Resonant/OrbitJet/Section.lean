module
public import Resonant.OrbitJet.Retraction

@[expose] public noncomputable section
namespace Corner.OrbitJet
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open PairAxes (Axes standard)
variable {k j n m : ℕ} {x y z : E (k+1+j)} {a b c : E (k+1)} {e w : E (j+1)}
  {p q : Field (k+1)} {d : Data (k+1)} {D : Set (E (k+1))}
  {r s t h R : ℝ} {v : Normal}
open Rotation (ray dir)
variable {g : E (k+1+j) ≃ₗᵢ[ℝ] E (k+1+j)}
    {U Y : Family (k+1+j)} {u u' : Field (k+1+j)}
    {A : Data n} {f l : Field n} {a₀ b₀ : E n} {F : Set (E (k+1+j))}
variable {K : ℝ} {W : Coeff (k+1+j)}
open Rotation (section_eq)
open Away
open Locality (FlatOnSet)

def sectionMap (k j : ℕ) : E (k+1+j) → E (k+1+j) :=
  ray (Rotation.pole j) ∘ quotient (k+1) j

def sectionValue (k j : ℕ) (U : Family (k+1+j)) : Family (k+1) :=
  fun h => U h ∘ ray (Rotation.pole j)

lemma enters (hp : HalfSpace d) (ha : a ∈ d.closed) (j : ℕ) (r : ℝ) :
    ray (Rotation.pole j) a ∈ (rotated d j r).closed := by
  rw [Rotation.closed hp,mem_preimage,section_eq (Rotation.pole_norm j) (hp _ ha).le]
  exact ha

lemma sect_reg (hp : HalfSpace d) (hx : x ∈ (rotated d j r).closed) :
    ContDiffAt ℝ ∞ (sectionMap k j) x := by
  rw [Rotation.closed hp] at hx
  exact (ray (k := k) (Rotation.pole j)).contDiff.contDiffAt.comp x (Rotation.smooth (hp _ hx))

lemma sect_mem (hp : HalfSpace d) (r : ℝ) (j : ℕ) :
    MapsTo (sectionMap k j) (rotated d j r).closed (rotated d j r).closed := by
  intro x hx
  rw [Rotation.closed hp] at hx
  exact enters hp hx _ _

lemma sect_field (hd : Geometry d) (hp : HalfSpace d)
    (hu : ClassicalField (rotated d j r) u) : ClassicalField d (u ∘ ray (Rotation.pole j)) := by
  refine ⟨fun a ha => (hu.1 _ (enters hp ha j r)).comp a
    (ray (k := k) (Rotation.pole j)).contDiff.contDiffAt,?_⟩
  intro a ha b hb
  have hn := hp _ (frontier_subset_closure ha)
  have hs := section_eq (Rotation.pole_norm j) hn.le
  have hx : ray (Rotation.pole j) a ∈ frontier (rotated d j r).Ω := by
    rwa [Rotation.boundary hd hp,mem_preimage,hs]
  have ht := Rotation.outward (hs.symm ▸ hn :
    0 < tau (quotient (k+1) j (ray (Rotation.pole j) a)))
    (show Outward d.Ω (quotient (k+1) j (ray (Rotation.pole j) a)) b by rwa [hs]) r
  rw [Rotation.fixed (Rotation.pole_norm j) hn] at ht
  rw [fderiv_comp _ ((hu.1 _ (frontier_subset_closure hx)).differentiableAt (by norm_num))
    (ray (Rotation.pole j)).differentiableAt,ContinuousLinearMap.fderiv,ContinuousLinearMap.comp_apply]
  exact hu.2 _ hx _ ht

namespace Retract
variable (hv : Calibrated v) (hd : Geometry d) (hp : HalfSpace d) (hj : 1 ≤ j)
    (ha : Geometry (rotated d j r)) (hD : Label d D)
    (hu : Reference v (rotated d j r) (quotient (k+1) j ⁻¹' D) U)
include hv hd hp hj ha hD hu

lemma uniform (S : Regime ℝ) :
    FlatOnSet S (fun _ => (rotated d j r).closed)
      (fun i => U (S.h i) - retract U (sectionMap k j) (S.h i)) := by
  intro K
  filter_upwards [S.down.eventually (fibre hv hd hp hj ha hD hu K)] with h hi x hx
  specialize hi x hx (sectionMap k j x)
  rw [Rotation.closed hp] at hx
  exact hi (section_eq (Rotation.pole_norm j) (hp _ hx).le).symm

lemma spatial (S : Regime ℝ) (n : ℕ) :
    Spatial S true (rotated d j r) n (fun i => U (S.h i) - retract U (sectionMap k j) (S.h i)) :=
  estimate ⟨_,ha⟩ hu (fun _ h => sect_reg hp h) (sect_mem hp r j)
    (uniform hv hd hp hj ha hD hu S) n

lemma residual_flat (S : Regime ℝ) :
    FlatOnSet S (fun _ => (rotated d j r).closed)
      (residual (rotated d j r) (retract U (sectionMap k j)) ∘ S.h) :=
  residual_cost ⟨_,ha⟩ hu (fun _ h => sect_reg hp h) (sect_mem hp r j)
    (uniform hv hd hp hj ha hD hu S)

end Retract

end Corner.OrbitJet
