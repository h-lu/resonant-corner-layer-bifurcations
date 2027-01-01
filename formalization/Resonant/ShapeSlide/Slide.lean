module
public import Resonant.ShapeSlide.Log

@[expose] public noncomputable section
namespace Corner.ShapeSlide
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

open ShapeSpeed

lemma tangent (D : Domain I K) (hu : Radial I U) (σ : Bool) :
    Tangent K σ (slide U) (slide (ShapeSlide.variation σ U)) := by
  filter_upwards [regular D hu] with y hy
  let g (t : ℝ) := path σ (y.1.1,y.1.2*y.2.1) t
  have he : ((g 0).1,y.2.2) = (y.1.1,y.2.2) ∧ (g 0).2 = y.1.2*y.2.1 := by simp [g]
  have hg := (smooth_path σ (y.1.1,y.1.2*y.2.1)).differentiable (by simp) 0
  have hs : DifferentiableAt ℝ (Function.uncurry U) (((g 0).1,y.2.2),(g 0).2) := by
    rw [he.1,he.2]; exact hy
  have ht : DifferentiableAt ℝ (track σ U (y.1.1,y.2.2) (y.1.2*y.2.1)) 0 :=
    hs.comp (f := fun t => (((g t).1,y.2.2),(g t).2)) 0
      ((hg.fst.prodMk (differentiableAt_const _)).prodMk hg.snd)
  rw [show (fun t => slide U (path σ y.1 t) y.2) =
      track σ U (y.1.1,y.2.2) (y.1.2*y.2.1) by
    funext t
    cases σ <;> simp [slide,path,track,mul_right_comm]]
  exact ht.hasDerivAt

lemma rated (D : Domain I K) (hu : Radial I U) (κ : Bool) :
    Rated K κ 0 (slide U) :=
  Rated.build (along D hu κ) fun σ =>
    ⟨_,along D (variation_radial D.opened hu σ) κ,tangent D hu σ⟩

lemma first (D : Domain I K) (hu : Radial I U) (hz : Vanishes I U) :
    Rated K false 1 (slide U) :=
  Rated.build (ShapeOrder.Along.bare (linear D hu hz)) fun σ =>
    ⟨_,ShapeOrder.Along.bare (linear D (variation_radial D.opened hu σ)
      (vanish_log D.opened hz σ)),tangent D hu σ⟩

lemma second (D : Domain I K) (hu : Radial I U) (hz : Vanishes I U)
    (he : ∀ p, Function.Even (U p)) : Rated K false 2 (slide U) :=
  Rated.build (ShapeOrder.Along.bare (quadratic D hu hz he)) fun σ =>
    ⟨_,ShapeOrder.Along.bare (quadratic D (variation_radial D.opened hu σ)
      (vanish_log D.opened hz σ) (even_log he σ)),tangent D hu σ⟩

end Corner.ShapeSlide
