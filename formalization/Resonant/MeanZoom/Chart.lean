module
public import Resonant.MeanZoom.Sign
public import Resonant.Means.Trace

@[expose] public noncomputable section
namespace Corner.MeanZoom
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped ContDiff RealInnerProductSpace NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Up Outside Zoom
variable {N n j k : ℕ} {d : Data N} {S : Set (Field N)} {D : Set (E N)}
  {x y e : E N} {f g u p : Field N} {s r₀ t ε : ℝ}
  {ι : Type} {l : Filter ι} {U : Ultrafilter ι} {A P Q : ι → Field N}
  {b a : ι → E N} {r h c : ι → ℝ} {B θ κ C ρ : ℝ} {M : ℕ} {v : Normal}
  {R : Refs N} {W : Jets N} {Y : Directions N}


structure Collection (v : Normal) (d : Data N) (S : Set (Field N)) (R : Refs N) : Prop where
  base : Geometry d
  pool : BoundedDirections d S
  bounds : ∃ Y W χ χb b, ReferenceBounds v (data d S) Y R W χ χb b

structure Sheet (v : Normal) (d : Data N) (S : Set (Field N)) (D : Set (E N)) (R : Refs N) :
    Prop extends Collection v d S R where
  label : Label d D

def baseR (d : Data N) (D : Set (E N)) (R : Refs N) (p : Field N) := R (d.mean p) D
def errorR (d : Data N) (D : Set (E N)) (R : Refs N) (p : Field N) :=
  residual (d.mean p) (baseR d D R p)
def zR (d : Data N) (D : Set (E N)) (R : Refs N) (p : Field N) :=
  Z (d.mean p) (baseR d D R p)
def seqR (d : Data N) (D : Set (E N)) (R : Refs N) (P : ι → Field N) (h : ι → ℝ) :=
  fun i => baseR d D R (P i) (h i)
def resR (d : Data N) (D : Set (E N)) (R : Refs N) (P : ι → Field N) (h : ι → ℝ) :=
  fun i => errorR d D R (P i) (h i)
def diffR (d : Data N) (D : Set (E N)) (R : Refs N) (P A : ι → Field N) (h : ι → ℝ) :=
  fun i => A i - seqR d D R P h i

namespace Sheet
variable (J : Sheet v d S D R)
include J

lemma geom (hp : p ∈ S) : Geometry (d.mean p) := Means.mean_geometry J.base (J.pool.1 _ hp)

lemma stream (hp : ∀ᶠ i in l, P i ∈ S) : Stream l d P := ⟨J.base,S,J.pool,hp⟩

lemma reference (hp : p ∈ S) : Reference v (d.mean p) D (baseR d D R p) := by
  obtain ⟨_,_,_,_,_,hb⟩ := J.bounds
  exact (hb.1.2.1 _ ⟨p,hp,rfl⟩ D J.label).1

lemma regular : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ p ∈ S,
    RegularReferenceAt (d.mean p) (baseR d D R p) t := by
  obtain ⟨_,_,_,_,_,hb⟩ := J.bounds
  exact hb.1.1.mono fun _ hi p hp => (hi _ ⟨p,hp,rfl⟩ D J.label).1

lemma smooth : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ p ∈ S,
    ClassicalField (d.mean p) (baseR d D R p t) ∧ Smooth d.closed (baseR d D R p t) := by
  filter_upwards [J.regular] with t ht p hp
  have hr := ht p hp
  have hs : Smooth d.closed (baseR d D R p t) := fun x hx =>
    (hr.2 _ hx).comp (f := fun y => (t,y)) x (contDiffAt_const.prodMk contDiffAt_id)
  exact ⟨⟨fun _ hx => (hs _ hx).of_le (by simp),hr.1⟩,hs⟩

lemma weights : ∃ m > 0, ∃ C > 0, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ p ∈ S, ∀ x ∈ d.closed,
    m * weight d t x - C ≤ zR d D R p t x ∧ |zR d D R p t x| ≤ C * weight d t x := by
  obtain ⟨_,_,_,_,_,hb⟩ := J.bounds
  obtain ⟨m,hm,C,hC,hb⟩ := hb.2.2.1
  refine ⟨m,hm,C,hC,?_⟩
  filter_upwards [hb] with t ht p hp x hx
  have h := ht _ ⟨p,hp,rfl⟩ D J.label x hx
  have he := (h.2 0 (by decide)).1
  simp only [logD,iteratedDeriv_zero,Real.exp_zero,mul_one] at he
  exact ⟨h.1,he⟩

end Sheet


end Corner.MeanZoom
