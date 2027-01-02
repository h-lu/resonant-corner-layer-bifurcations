module
public import Resonant.ShapeLimit.Balance

@[expose] public noncomputable section
namespace Corner.ShapePlace
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Outside ShapeAngle TubeChart ShapeDefect ShapeLimit
variable {v : Normal} {P : Revolution} {K : Set ℝ} {S : ℕ → ShapeODE.Profile}
    {d : Data 3} {D : Set (E 3)} {U : Family 3} {A : Coeff 3} {g : Placement}
    {a b s t h r ρ x φ z C : ℝ} {i j k l : ℕ} {M : Cylinder}
    {θ : Line} {α : ℕ → ℝ}

lemma revolve (hf : TorusFamily P) (hr : ρ ∈ P.I) : Revolved P ρ (base P ρ) := by
  obtain ⟨⟨hi,_,⟨Ω,hΩ,he,hu⟩,_⟩,hq⟩ := hf.2.2.2.2.2.2 ρ hr
  have H := frame hf hr
  have hm (t : ℝ) : (base P ρ).γ t ∈ frontier Ω := by
    rw [he]
    exact mem_range_self _
  have hn (t : ℝ) := boundary_inner hΩ.1 (H.ga.differentiable (by simp) t).hasDerivAt hm
    (show Outward Ω ((base P ρ).γ t) ((base P ρ).n t) from hu _)
  refine ⟨⟨H,fun t => (hn t).1,fun t => (hn t).2⟩,rfl,fun _ => rfl,?_,?_,?_⟩
  · have hmono := strictMono_of_deriv_pos (forward hf hr)
    have hmem (x) (hx : x ∈ Ico 0 period) :
        inverse P ρ x ∈ Ico (inverse P ρ 0) (inverse P ρ 0 + period) := by
      refine ⟨hmono.monotone hx.1,?_⟩
      rw [← shift hf hr,zero_add]
      exact hmono hx.2
    exact fun x hx y hy he => hmono.injective
      (shift_inj (hf.2.2.2.1 ρ hr).1 hi (inverse P ρ 0) (hmem _ hx) (hmem _ hy) he)
  · intro t
    refine ⟨angle P ρ t,congrArg (P.γ ρ) ?_⟩
    exact Function.leftInverse_invFun (increasing hf hr).injective t
  exact fun x => ⟨inverse P ρ x,rfl,rfl,(hq _).2.1⟩

abbrev foot (P : Revolution) (ρ : ℝ) (g : Placement) := Placed (base P ρ) g

structure Realization (P : Revolution) (ρ : ℝ) (d : Data 3) (g : Placement) : Prop where
  family : TorusFamily P
  inside : ρ ∈ P.I
  geom : Geometry d
  label : Label d (torus P ρ g)
  agree : Realizes P ρ g d.q (Lap d.p)

namespace Realization
variable (H : Realization P ρ d g)
include H

lemma rev : Revolved P ρ (base P ρ) := ShapePlace.revolve H.family H.inside
lemma on : TubeChart.image (foot P ρ g) ⊆ d.surface := by
  unfold foot
  rw [H.rev.image_eq]
  exact H.label.1
lemma mem (x φ : ℝ) : foot P ρ g x φ ∈ torus P ρ g := by
  rw [← H.rev.image_eq]
  exact ⟨(x,φ),rfl⟩
lemma surface (x φ : ℝ) : foot P ρ g x φ ∈ d.surface := H.label.1 (H.mem x φ)
lemma gap (x φ : ℝ) : d.κ (foot P ρ g x φ) = 1/(radius P ρ x)^3 :=
  (H.rev.geometry H.geom H.on H.agree _ _).1
lemma tube_eq : tube d (foot P ρ g) = sweep (base P ρ) g :=
  H.rev.tube_eq H.geom H.on H.agree
lemma ray (x φ r : ℝ) :
    d.atR (foot P ρ g x φ) r = g (revPoint P ρ (inverse P ρ x) φ r) := by
  change tube d (foot P ρ g) (r,x,φ) = _
  rw [H.tube_eq]
  simp [sweep,spin_apply,line,base,ShapeAngle.pull,revPoint]

end Realization

end Corner.ShapePlace
