module
public import Resonant.FibreGauge.Field
public import Resonant.WavePhase.Cut

@[expose] public noncomputable section
namespace Corner.FibreGauge
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open PairAxes (Axes)
variable {k j n m : ℕ} {x y z : E (k+1+j)} {a b c : E (k+1)} {e w : E (j+1)}
  {p q : Field (k+1)} {d : Data (k+1)} 
  {r s t h R : ℝ} {v : Normal}
open Physical (standard)
open Rotation (weighted heightL heightL_apply tau_smooth)
open Flatten (D)

class Warp where
  g : Line
  smooth : ContDiff ℝ ∞ g
  pos : ∀ s, 0 < g s

def Agrees (j : ℕ) (K : Set ℝ) (W : Warp) :=
  ∀ x ∈ K, W.g =ᶠ[𝓝 x] factor j

theorem extend (j : ℕ) {K : Set ℝ} (hk : IsCompact K) (ht : K ⊆ Ioi 0) :
    ∃ W : Warp, Agrees j K W := by
  have hl : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (fun a : ℝ => -(j:ℝ)/2 * Real.log a) y := by
    intro x hx
    filter_upwards [lt_mem_nhds (ht hx)] with y hy
    exact contDiffAt_const.mul (contDiffAt_id.log (ne_of_gt hy))
  obtain ⟨g,hg,_,he⟩ := WavePhase.extend hk hl
  refine ⟨⟨fun a => Real.exp (g a),hg.exp,fun _ => Real.exp_pos _⟩,?_⟩
  intro x hx
  filter_upwards [he x hx,lt_mem_nhds (ht hx)] with y hy hy'
  rw [hy,factor,Real.rpow_def_of_pos hy',mul_comm]

theorem domain (j : ℕ) (hd : Geometry d) (hp : HalfSpace d) :
    ∃ W : Warp, Agrees j (tau '' d.closed) W := by
  apply extend j (hd.domain.2.1.isCompact_closure.image (tau_smooth k).continuous)
  rintro _ ⟨a,ha,rfl⟩
  exact hp a ha

end Corner.FibreGauge
