module
public import Resonant.ShapeKinetic.Chain

@[expose] public noncomputable section
namespace Corner.ShapeKinetic
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}
open ShapeStrip ShapeOrder ShapeTaylor
open ShapeODE (Profile Sector Growing)
variable {B : Block v P} {u : graph S.A} {σ τ : Bool} {γ D : ℝ}
variable {U V W : Profile} {f g : Line} {κ : Bool} {m₀ : ℤ}
open ShapeSlide
open ShapeAngle (base)

def normalRate (P : Revolution) := step * slide (logZ P)
def tangentRate (P : Revolution) := step * slide (logX P)
def shift (P : Revolution) := step * ShapeOrder.normal * slide (twist P)

def normalRow (P : Revolution) (q p : Plane) : Row := ![-normalRate P q p,1,0]
def tangentRow (P : Revolution) (q p : Plane) : Row :=
  ![-tangentRate P q p,-shift P q p,1]

def potential (B : Block v P) : ShapeOrder.Family := fun q p =>
  (slide (width P) q p)^2 * pot (B.Y q.1) q.2 p - 2 * v.lower p.1

def change (B : Block v P) (i j : Axis) : ShapeOrder.Family := fun q p =>
  outer (slide (zz P) q p) (normalRow P q p) i j - outer 1 Strip.normal i j +
  (outer (slide (xx P) q p) (tangentRow P q p) i j - outer (q.1^2) Strip.tangent i j) +
  outer (potential B q p) val i j

lemma rows (B : Block v P) (hp : InBand q.2 p) (hd : ValidAt P q p) :
    dZ (B.Y q.1) q.2 p = normalRow P q p ∧
    Band.nx (B.Y q.1) ⟨q.2,p,hp⟩ = tangentRow P q p := by
  constructor
  · change ![-rateZ (base P q.1) q.2 p,1,0] = _
    rw [hd.normal_rate]
    rfl
  change ![-(q.2*rateX (base P q.1) q.2 p),-(q.2*Strip.drift (base P q.1) p),1] = _
  rw [hd.tangent_rate,drift P q p,← mul_assoc q.2 p.1]
  rfl

lemma change_eq (B : Block v P) (hp : InBand q.2 p) (hd : ValidAt P q p) (i j : Axis) :
    Band.change v (B.Y q.1) ⟨q.2,p,hp⟩ i j = change B i j q p := by
  obtain ⟨hn,ht⟩ := rows B hp hd
  have he : slide (width P) q p = valB (B.Y q.1) q.2 p :=
    Band.b_eq (B.Y q.1) ⟨q.2,p,hp⟩
  rw [Band.change,hn,ht,change]
  congr 1
  change outer (fV (B.Y q.1) q.2 p) val i j - outer (2*v.lower p.1) val i j = _
  rw [outer,outer,outer,potential,he,fV]
  ring

lemma model (hk : K ⊆ interior B.K) (hs : S.L.potential = v.lower) (i j : Axis) :
    Agree K (change B i j * gate * ShapeOrder.weighted i j) (ShapeSpeed.matrix B S i j) := by
  have ho : ∀ᶠ y in tests K, B.OpenAt y.1.1 y.1.2 := by
    filter_upwards [inside K,(time K).eventually B.open_at] with y hy hh
    exact hh _ (hk hy.1)
  filter_upwards [valid hk,ho] with y hy hh
  filter_upwards [hy,hh] with q hd hq
  simp only [Pi.mul_apply,ShapeOrder.weighted,ShapeSpeed.matrix]
  by_cases hp : InBand q.2 y.2
  · have he := Band.restore hs (B.Y q.1) ⟨q.2,y.2,hp⟩ i j
    rw [change_eq B hp hd] at he
    rw [he,mul_comm (change _ _ _ _ _),← mul_assoc]
    rfl
  have he : gate q y.2 = 0 := hq.off (le_of_not_ge hp)
  rw [he,mul_zero,zero_mul,(hq.corrected S i j).off _ hp]

end Corner.ShapeKinetic
