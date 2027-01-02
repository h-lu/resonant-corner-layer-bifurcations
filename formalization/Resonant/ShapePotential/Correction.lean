module
public import Resonant.ShapePotential.Parity

@[expose] public noncomputable section
namespace Corner.ShapePotential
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
open ShapeSlide ShapeSpeed

open ShapeKinetic (width width_reg radius_reg)

lemma width_change (hf : TorusFamily P) (D₀ : ShapeSlide.Domain P.I K) :
    ShapeOrder.Pure K 1 (slide (width P ^ 2 - ShapeKinetic.radius P ^ 2)) := by
  refine cancellation D₀ (difference (ShapeKinetic.square (width_reg hf))
    (ShapeKinetic.square (radius_reg hf))) ?_
  intro ρ hr x
  simp only [Pi.sub_apply,Pi.pow_apply,ShapeKinetic.width_zero,sub_self]

lemma potential (hk : K ⊆ interior B.K) (D₀ : ShapeSlide.Domain P.I K) :
    ShapeOrder.Pure K 1 (ShapeKinetic.potential B) := by
  have h₁ := (width_change B.family D₀).mul_even (rated_term B D₀ 0) (even B)
  have h₂ := ShapeSlide.mul D₀ (ShapeKinetic.square (width_reg B.family)) 1 (sum_pure hk D₀)
  have hc := (h₁.add h₂).mul_even (Rated.constant K false 2) (fun _ _ => rfl)
  apply hc.congr
  filter_upwards [inside K] with y hy
  filter_upwards [continuousAt_fst.eventually (B.family.1.mem_nhds (D₀.inside hy.1))] with q hq
  have he : pot (B.Y q.1) q.2 y.2 = 2 * (term B 0 q y.2 + total B q y.2) := rfl
  simp only [ShapeKinetic.potential,he,Pi.add_apply,Pi.mul_apply,ShapeOrder.const]
  rw [← center B hq y.2]
  simp only [slide,Pi.sub_apply,Pi.pow_apply]
  ring

theorem tested (hk : K ⊆ interior B.K) (hc : IsCompact K) (hs : S.L.potential = v.lower) :
    TestedBlock B K S := by
  have D₀ : ShapeSlide.Domain P.I K :=
    ⟨B.family.1,hc,hk.trans (interior_subset.trans B.inside)⟩
  exact ShapeOrder.tested hk (ShapeKinetic.slots D₀ hk hs (potential hk D₀))

theorem uniform (hk : K ⊆ interior B.K) (hc : IsCompact K) (G : Rungs.Ground v S γ) :
    ∃ D > 0, ∃ ε, ShapeSpeed.Uniform B K S γ D D ε :=
  apply_tests G hc hk (tested hk hc G.potential)

end Corner.ShapePotential
