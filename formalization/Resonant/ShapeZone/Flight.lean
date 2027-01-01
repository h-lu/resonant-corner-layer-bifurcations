module
public import Resonant.ShapeZone.Gram

@[expose] public noncomputable section
namespace Corner.ShapeZone
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {l k m n : ℕ} {p q : Plane}
open ShapeStrip GroundBand Rayleigh ShapePair Away Mixed JetPull
open PairResolvent (coercive)
open ShapeCount (Ready)
variable {B : Block v P} {σ τ : Bool} {γ D A : ℝ}
  {ι : Type} {R : Regime ι} {d : ι → ℝ} {N M : ι → ℕ}
open ShapeBox (Hub moved shift shift_zero)
variable {y : Hub} {w : ι → Hub} {f : ι → Wave}

namespace Zone
variable (Z : Zone v K γ d R N M) (H : Ready B K S γ C ε)
include Z H

lemma local_coordinates :
    ∀ᶠ i in R.l, ∀ᶠ y in 𝓝 (0:Hub),
      ShapeFrame.Coordinates (wave B (N i) (M i) (shift d R i y))
        (pr B S (coefficient S γ C) (N i) (M i) (ShapeFrame.seed v (N i)) (shift d R i y))
        (pr B S (coefficient S γ C) (N i) (M i) (star (ShapeFrame.seed v (N i))) (shift d R i y))
        ‖bracket (ShapeFrame.seed v (N i)) (wave B (N i) (M i) (shift d R i y))‖
        (bracket (star (wave B (N i) (M i) (shift d R i y))) (ShapeFrame.seed v (N i))) := by
  filter_upwards [Z.box H,Z.rim H,Z.nonzero,Z.point H] with i hb hr hn hi
  have hs : Tendsto (shift d R i) (𝓝 0) (𝓝 (d i,R.h i)) := by
    rw [← shift_zero d R i]
    exact (ShapeBox.shift_smooth d R i).continuous.continuousAt
  have hg := open_rim (A := coefficient S γ C) (m := M i) (n := N i) H.interval hb hr
  filter_upwards [hs.eventually hg,hs.eventually ((B.isOpen_box ε).eventually_mem hb)] with y hy hx
  exact coordinates H.interval hx H.ground.potential (width_pos hi.coefficient_pos hx.2.1) hn hy

lemma gram (hl : Close B d R N M) :
    Tendsto (fun i => ShapeFrame.measure
      (projected B S (coefficient S γ C) d R N M (fun k => ShapeFrame.seed v (N k)) i 0)
      (projected B S (coefficient S γ C) d R N M (fun k => star (ShapeFrame.seed v (N k))) i 0))
      R.l (𝓝 (1,0)) := by
  unfold projected
  simp only [ShapeFrame.measure_map,shift_zero]
  apply gram_limit (U := fun i => wave B (N i) (M i) (d i,R.h i))
    (fun i => ShapeFrame.seed_rapid B.cal (N i)) _ hl
  filter_upwards [Z.local_coordinates H] with i hi
  simpa only [shift_zero] using hi.self_of_nhds

theorem flight_path (hl : Close B d R N M) (n : ℕ) :
    Path R (fun _ => (0:Hub)) false n (flight B d R N M) := by
  have ht := leading_path B.cal (Z.cost_n H) n
  have hf (i : ι) := ShapeFrame.seed_rapid B.cal (N i)
  have hx := Z.projected_path H hf ht.1
  have hy := Z.projected_path H (fun i => star_rapid (hf i)) ht.2
  apply ShapeFrame.oriented_path hx hy (Z.gram H hl)
  filter_upwards [Z.local_coordinates H] with i hi
  filter_upwards [hi] with y he
  exact he.act (Orbit.action y.2)

end Zone

end Corner.ShapeZone
