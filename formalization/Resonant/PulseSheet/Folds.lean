module
public import Resonant.PulseSheet.Direction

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
namespace Patch
variable (s : Patch A U χ H L T p β ξ)
include s

open LogBounds
lemma nondegenerate (ht : |t| < H^p) (hx : |x| < H^T)
    (hy : χ.Y t x = 0)
    (hm : χ.m t = 0)
    (hn : deriv χ.m t ≠ 0) :
    let w := deriv (state A U χ H t) x
    let u := state A U χ H t x
    Folds.L ((timeH H t)^3) u w = 0 ∧ pair A w (w*w) ≠ 0 ∧
      Folds.speed ((timeH H t)^3) u w ≠ 0 := by
  have he : ∀ᶠ y in 𝓝 x, eqn ((timeH H t)^3) (state A U χ H t y) 0 =
      (χ.Y t y)^2 • mark A χ.ψ H t := by
    filter_upwards [continuousAt_id.abs.eventually (Iic_mem_nhds hx)] with y hy
    rw [s.equation (x := y) ht.le hy,hm,zero_add]
  have hs := s.state_x ht.le hx
  have hc := s.coord_x ht.le hx.le
  have hw := tangent (hs.differentiableAt (by simp)) (hc.1.differentiableAt (by simp)) he
  rw [hy,mul_zero,zero_mul,zero_smul] at hw
  have hz := s.pairing_ne ht.le hx hw
  refine ⟨hw,(vertical hs hc.1 he hy hc.2.ne' hz).2,?_⟩
  apply horizontal ((s.state_t ht hx.le).differentiableAt (by simp))
    ((s.mark_reg ht).differentiableAt (by simp))
    (((time_smooth H).pow 3).differentiable (by simp) t)
    ((s.slice _ ht.le).smooth.differentiableAt (by simp))
    ((s.coord_t ht.le hx.le).differentiableAt (by simp)) _ hy hm hn hw hz
  exact (continuousAt_id.abs.eventually (Iic_mem_nhds ht)).mono fun _ hu => s.equation hu hx.le


lemma fold (ht : |t| < H^p) (hm : χ.m t = 0) (hn : deriv χ.m t ≠ 0)
    (hz : Count A.d (timeH H t) (sheet U χ H ξ t 0) {0} 1) :
    Fold A.d (timeH H t) (sheet U χ H ξ t 0) := by
  have hy : (0:ℝ)^2 = -χ.m t := by rw [hm]; norm_num
  have hx := s.root_x ht.le hy
  obtain ⟨hw,hc,hv⟩ := s.nondegenerate ht hx.1 hx.2.1 hm hn
  exact fold_of_kernel (s.solves ht.le hy) (state_real (s.slice _ ht.le) hx.1.le) hz hw hc hv

theorem physical {D : Set (E N)} {M : ℕ} (hr : H^r < H^p)
    (h₀ : Count A.d H (U H) (Iio (-(H^L/2))) j)
    (he : Turning.Slices A.d D a M 0 H r σ)
    (hm : σ.m = χ.m) (hu : σ.u = sheet U χ H ξ)
    (hs : ∀ t : ℝ, |t| ≤ H^r → ∀ y, y^2 = -χ.m t →
      SignedInertia A.d (timeH H t) (sheet U χ H ξ t y) j y) :
    PulseArc.PhysicalWindow A.d D U a M H L r σ j := by
  refine ⟨h₀,?_,he,?_,?_⟩
  · rw [hm,hu]
    exact s.embeds hr
  · rw [hm,hu]
    exact hs
  rw [hm,hu]
  intro t ht hx hd
  have hz := (hs t ht 0 (by rw [hx]; norm_num)).2
  rw [ite_eq_left rfl] at hz
  exact s.fold (ht.trans_lt hr) hx hd hz

end Patch


end Corner.PulseSheet
