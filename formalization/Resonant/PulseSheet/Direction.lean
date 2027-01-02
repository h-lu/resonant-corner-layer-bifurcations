module
public import Resonant.PulseSheet.Equation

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

lemma path {g k : Line} (hg : ContDiffAt ℝ ∞ g u) (hk : ContDiffAt ℝ ∞ k u)
    (hs : Slice A A.d U χ H L T (g u)) (hx : |k u| ≤ H^T) :
    joint A (fun t => graph U χ H (g t,k t)) u := by
  intro z hz
  exact (smooth hs hx hz).comp (f := fun a : ℝ × E N => ((g a.1,k a.1),a.2)) (u,z)
    (((hg.comp (u,z) contDiffAt_fst).prodMk (hk.comp (u,z) contDiffAt_fst)).prodMk contDiffAt_snd)

namespace Patch
variable (s : Patch A U χ H L T p β ξ)
include s

lemma state_x (ht : |t| ≤ H^p) (hx : |x| < H^T) : ContDiffAt ℝ ∞ (state A U χ H t) x := by
  have hs : ∀ᶠ y in 𝓝 x, joint A (fun z => graph U χ H (t,z)) y :=
    (continuousAt_id.abs.eventually (Iic_mem_nhds hx)).mono fun _ hy =>
      path (g := fun _ => t) (k := id) contDiffAt_const contDiffAt_id (s.slice _ ht) hy
  exact (repr hs).smooth

lemma state_t (ht : |t| < H^p) (hx : |x| ≤ H^T) :
    ContDiffAt ℝ ∞ (fun u => state A U χ H u x) t := by
  have hs : ∀ᶠ u in 𝓝 t, joint A (fun z => graph U χ H (z,x)) u :=
    (continuousAt_id.abs.eventually (Iic_mem_nhds ht)).mono fun _ hu =>
      path (g := id) (k := fun _ => x) contDiffAt_id contDiffAt_const (s.slice _ hu) hx
  exact (repr hs).smooth

lemma measure (ht : |t| ≤ H^p) (hx : |x| < H^T) :
    pair A (ref A χ.ψ t) (deriv (state A U χ H t) x) = timeH H t := by
  have hu := ((s.state_x ht hx).differentiableAt (by simp)).hasDerivAt
  have hd := (pair A (ref A χ.ψ t)).hasFDerivAt.comp_hasDerivAt x hu
  have he : (pair A (ref A χ.ψ t) ∘ state A U χ H t) =ᶠ[𝓝 x]
      fun y => offsetAt A χ.ψ U H t + timeH H t * y :=
    (continuousAt_id.abs.eventually (Iic_mem_nhds hx)).mono fun _ hy =>
      (pair_rep (joint.rep (B := A) (F := χ.ψ) (t := t) (s.slice _ ht).frame.2.1)
        (state_real (s.slice _ ht) hy)).trans (offset (s.slice _ ht) hy)
  have hs := ((hasDerivAt_id' x).const_mul (timeH H t)).const_add (offsetAt A χ.ψ U H t)
  rw [mul_one] at hs
  exact hd.unique (hs.congr_of_eventuallyEq he)

lemma pairing_ne (ht : |t| ≤ H^p) (hx : |x| < H^T)
    (hw : Folds.L ((timeH H t)^3) (state A U χ H t x) (deriv (state A U χ H t) x) = 0) :
    covector ((timeH H t)^3) (state A U χ H t x) (deriv (state A U χ H t) x)
      (mark A χ.ψ H t) ≠ 0 := by
  rw [mark,map_smul,smul_eq_mul,covector_S hw,Folds.pair_comm,s.measure ht hx]
  have hh := (s.slice _ ht).time
  have hm := s.mass_pos ht
  positivity

end Patch


end Corner.PulseSheet
