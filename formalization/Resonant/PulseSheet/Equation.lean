module
public import Resonant.PulseSheet.Embed

@[expose] public noncomputable section
namespace Corner.PulseSheet
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
open Directional Corner.Germ Corner.Separation
variable {ι : Type} {R : Regime ι} {n k i j : ℕ}
  {N : ℕ} {B : Base N} {d : Data N} {U : Family N} {χ : RealChart N} {f : ι → RealPath N}
  {H t h K T β p L A₀ δ c ε b y x Y P W : ℝ}
open Turning
variable {A : Base N} {ξ : ℝ → Line} {σ : ScalarChart N} {z : E N} {r a u : ℝ}

open LogBounds

lemma reference (s : Slice A A.d U χ H L T t) :
    ClassicalField A.d (U (timeH H t)) :=
  ⟨fun _ hz => (joint_slice (s.reg _ hz)).of_le (by simp),s.neu⟩

lemma classical (s : Slice A A.d U χ H L T t) (hx : |x| ≤ H^T) :
    ClassicalField A.d (graph U χ H (t,x)) :=
  lift_classical (reference s) (s.wave_classical hx)

lemma pde (s : Slice A A.d U χ H L T t) (hx : |x| ≤ H^T) (hz : z ∈ A.d.Ω) :
    Corner.F A.d (timeH H t) (graph U χ H (t,x)) z =
      (timeH H t)^2 * (χ.G t x * χ.ψ t z) := by
  have he := (s.graph hx).2.2.2.1 z hz
  change Corner.P _ _ _ _ z + residual _ _ _ z + (χ.w t x z)^2 = _ at he
  rw [graph,lift_identity (B := A) s.time (reference s) (s.wave_classical hx)
    (subset_closure hz),← add_assoc,he]

def state (A : Base N) (U : Family N) (χ : RealChart N) (H t x : ℝ) :=
  Away.trace A (graph U χ H (t,x))

lemma state_real (s : Slice A A.d U χ H L T t) (hx : |x| ≤ H^T) :
    Realizes A (graph U χ H (t,x)) (state A U χ H t x) :=
  Away.trace_eq _ fun z hz => (smooth s hx hz).comp (f := fun y => ((t,x),y)) z
    (contDiffAt_const.prodMk contDiffAt_id)

lemma state_equation (s : Slice A A.d U χ H L T t) (hx : |x| ≤ H^T) :
    eqn ((timeH H t)^3) (state A U χ H t x) 0 =
      ((timeH H t)^2 * χ.G t x) • S A (ref A χ.ψ t) := by
  rw [← map_smul,eqn,sub_eq_iff_eq_add,← map_add]
  apply classical_eq_open (pow_pos s.time _) (classical s hx) (state_real s hx)
  intro z hz
  have hv : Realizes A (χ.ψ t) (ref A χ.ψ t) := joint.rep s.frame.2.1
  have he := pde s hx hz
  rw [ContinuousMap.add_apply,rhs_apply,ContinuousMap.zero_apply,add_zero,
    ContinuousMap.smul_apply,smul_eq_mul,← state_real s hx z,← hv z]
  unfold Corner.F at he
  linarith only [he]

namespace Patch
variable (s : Patch A U χ H L T p β ξ)
include s

lemma solves (ht : |t| ≤ H^p) (hy : y^2 = -χ.m t) :
    Solves A.d (timeH H t) (sheet U χ H ξ t y) := by
  obtain ⟨hx,_,hg⟩ := s.root_x ht hy
  have hs := s.slice _ ht
  refine ⟨hs.time,classical hs hx.le,fun z hz => ?_⟩
  rw [sheet,pde hs hx.le hz,hg,zero_mul,mul_zero]

lemma mass_pos (ht : |t| ≤ H^p) : 0 < moment (ref A χ.ψ t) := by
  rw [moment,pair_cube (joint.rep (B := A) (F := χ.ψ) (t := t) (s.slice _ ht).frame.2.1)]
  exact (s.slice _ ht).frame.2.2.2.2

lemma mark_reg (ht : |t| < H^p) : ContDiffAt ℝ ∞ (mark A χ.ψ H) t :=
  mark_smooth ((continuousAt_id.abs.eventually (Iic_mem_nhds ht)).mono
    fun _ hu => (s.slice _ hu).frame.2.1) (s.mass_pos ht.le)

lemma equation (ht : |t| ≤ H^p) (hx : |x| ≤ H^T) :
    eqn ((timeH H t)^3) (state A U χ H t x) 0 =
      (χ.m t + (χ.Y t x)^2) • mark A χ.ψ H t := by
  have hs := s.slice _ ht
  have he : moment (ref A χ.ψ t) * χ.G t x = χ.m t + (χ.Y t x)^2 := by
    rw [moment,pair_cube (joint.rep (B := A) (F := χ.ψ) (t := t) hs.frame.2.1)]
    exact (hs.graph hx).2.2.2.2.2.2.2.2.2.1
  rw [state_equation hs hx,mark,← he,smul_smul]
  congr 1
  field_simp [(s.mass_pos ht).ne']

end Patch


end Corner.PulseSheet
