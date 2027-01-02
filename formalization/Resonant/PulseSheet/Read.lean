module
public import Resonant.PulseSheet.Patch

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

def readout (A : Base N) (U : Family N) (χ : RealChart N) (H : ℝ) (z : ℝ × ℝ) :=
  χ.Y z.1 ((z.2-offsetAt A χ.ψ U H z.1)/timeH H z.1)

lemma offset (hs : Slice A A.d U χ H L T t) (hx : |x| ≤ H^T) :
    Pairing A.d (χ.ψ t) (graph U χ H (t,x)) =
      offsetAt A χ.ψ U H t + timeH H t * x := by
  have hv : Realizes A (U (timeH H t)) (Directional.restrict A (U (timeH H t))) :=
    restrict_real fun z hz => (joint_slice (hs.reg z hz)).continuousAt.continuousWithinAt
  change Pairing A.d (χ.ψ t) (U (timeH H t) + timeH H t • χ.w t x) =
    Pairing A.d (χ.ψ t) (U (timeH H t)) + timeH H t * x
  rw [← pair_rep hs.vec_real (hv.add ((hs.wave_real hx).smul _)),map_add,map_smul,smul_eq_mul,
    amplitude hs hx,pair_rep hs.vec_real hv]

namespace Patch
variable (s : Patch A U χ H L T p β ξ)
include s

lemma offset_smooth (ht : |t| < H^p) :
    ContDiffAt ℝ ∞ (offsetAt A χ.ψ U H) t := by
  apply obs_reg
  filter_upwards [continuousAt_id.abs.eventually (Iic_mem_nhds ht)] with u hu
  have hp := s.slice u hu
  refine ⟨hp.frame.2.1,fun z hz => ?_⟩
  exact (hp.reg z hz).comp (f := fun a : ℝ × E N => (timeH H a.1,a.2))
    (u,z) (((time_smooth H).contDiffAt.comp _ contDiffAt_fst).prodMk contDiffAt_snd)

lemma lift_smooth (ht : |t| ≤ H^p) (hy : |y| ≤ H^β) (hz : z ∈ A.d.closed) :
    ContDiffAt ℝ ∞ (fun a : (ℝ × ℝ) × E N => sheet U χ H ξ a.1.1 a.1.2 a.2) ((t,y),z) := by
  have hs := s.inverse t ht y hy
  exact (smooth (s.slice _ ht) hs.1.le hz).comp (f := fun a : (ℝ × ℝ) × E N =>
    ((a.1.1,ξ a.1.1 a.1.2),a.2)) ((t,y),z)
      ((contDiffAt_fst.fst.prodMk (hs.2.2.comp ((t,y),z) contDiffAt_fst)).prodMk contDiffAt_snd)

lemma read (ht : |t| < H^p) (hy : |y| ≤ H^β) :
    let z := (t,Pairing A.d (χ.ψ t) (sheet U χ H ξ t y))
    ContDiffAt ℝ ∞ (readout A U χ H) z ∧ readout A U χ H z = y := by
  obtain ⟨hx,hxy,_⟩ := s.inverse t ht.le y hy
  have hs := s.slice _ ht.le
  dsimp only [sheet]
  rw [offset hs hx.le]
  let z := (t,offsetAt A χ.ψ U H t + timeH H t * ξ t y)
  have he : (z.2 - offsetAt A χ.ψ U H z.1) / timeH H z.1 = ξ t y := by
    dsimp only [z]
    rw [add_sub_cancel_left,mul_div_cancel_left₀ _ hs.time.ne']
  constructor
  · have hc := (hs.graph hx.le).2.2.2.2.2.2.2.1
    rw [← he] at hc
    exact hc.comp (f := fun a : ℝ × ℝ => (a.1,(a.2-offsetAt A χ.ψ U H a.1)/timeH H a.1)) z
      (contDiffAt_fst.prodMk ((contDiffAt_snd.sub
        ((s.offset_smooth ht).comp z contDiffAt_fst)).div
          ((time_smooth H).contDiffAt.comp z contDiffAt_fst) hs.time.ne'))
  · change χ.Y t ((z.2 - offsetAt A χ.ψ U H z.1) / timeH H z.1) = y
    rwa [he]

end Patch


end Corner.PulseSheet
