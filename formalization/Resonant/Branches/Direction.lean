module
public import Resonant.Branches.Equation

@[expose] public noncomputable section
namespace Corner.Turning
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
variable {f g : Line} {r d e c a b l u x y t : ℝ}

open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne Mixed
variable {N : ℕ} {B : Base N} {U : Family N} {v : Normal} {D : Set (E N)}
    {H : ℕ → ℝ} {J : ℕ → ℕ} {L A₀ h K T p q β : ℝ} {j : ℕ}
    {F : Family N} {W : ℝ × ℝ → Field N} {χ : ScalarChart N}

open LogBounds

lemma path_joint {g k : Line} (hg : ContDiffAt ℝ ∞ g u) (hk : ContDiffAt ℝ ∞ k u)
    (hp : GraphPoint B U j h a F W (g u) (k u)) :
    joint B (fun t => physicalGraph U h W (g t,k t)) u := by
  intro z hz
  exact (graph_joint hp hz).comp (f := fun a : ℝ × E N => ((g a.1,k a.1),a.2)) (u,z)
    (((hg.comp (u,z) contDiffAt_fst).prodMk (hk.comp (u,z) contDiffAt_fst)).prodMk contDiffAt_snd)

namespace Local
variable (s : Local B U j h L A₀ c K T q β p F W)
include s

lemma state_x (ht : |t| ≤ h^q) (hx : |x| < h^T) : ContDiffAt ℝ ∞ (stateAt B U h W t) x := by
  have hs : ∀ᶠ y in 𝓝 x, joint B (fun z => physicalGraph U h W (t,z)) y :=
    (continuousAt_id.abs.eventually (Iic_mem_nhds hx)).mono fun _ hy =>
      path_joint (g := fun _ => t) (k := id) contDiffAt_const contDiffAt_id (s.data.graph ht hy)
  exact (repr hs).smooth

lemma state_t (ht : |t| < h^q) (hx : |x| ≤ h^T) :
    ContDiffAt ℝ ∞ (fun u => stateAt B U h W u x) t := by
  have hs : ∀ᶠ u in 𝓝 t, joint B (fun z => physicalGraph U h W (z,x)) u :=
    (continuousAt_id.abs.eventually (Iic_mem_nhds ht)).mono fun _ hu =>
      path_joint (g := id) (k := fun _ => x) contDiffAt_id contDiffAt_const (s.data.graph hu hx)
  exact (repr hs).smooth

lemma measure (ht : |t| ≤ h^q) (hx : |x| < h^T) :
    pair B (ref B F t) (deriv (stateAt B U h W t) x) = timeH h t := by
  have hu := ((s.state_x ht hx).differentiableAt (by simp)).hasDerivAt
  have hd := (pair B (ref B F t)).hasFDerivAt.comp_hasDerivAt x hu
  have he : (pair B (ref B F t) ∘ stateAt B U h W t) =ᶠ[𝓝 x]
      fun y => offsetAt B F U h t + timeH h t * y :=
    (continuousAt_id.abs.eventually (Iic_mem_nhds hx)).mono fun _ hy =>
      observed_state (s.data.graph ht hy)
  have hs := ((hasDerivAt_id' x).const_mul (timeH h t)).const_add (offsetAt B F U h t)
  rw [mul_one] at hs
  exact hd.unique (hs.congr_of_eventuallyEq he)

lemma pairing_ne (ht : |t| ≤ h^q) (hx : |x| < h^T)
    (hw : Folds.L ((timeH h t)^3) (stateAt B U h W t x) (deriv (stateAt B U h W t) x) = 0) :
    covector ((timeH h t)^3) (stateAt B U h W t x) (deriv (stateAt B U h W t) x)
      (mark B F h t) ≠ 0 := by
  rw [mark,map_smul,smul_eq_mul,covector_S hw,Folds.pair_comm,s.measure ht hx]
  have hh := (s.zero_graph ht).sec.reg.pos
  have hm := s.mass_pos ht
  positivity

end Local

end Corner.Turning
