module
public import Resonant.ShellPerturb.Number

@[expose] public noncomputable section
namespace Corner.ShellPerturb
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
open Physical Nonlinear Folds Reduce Locality
variable {N i j k l n m : ℕ} {d e : Data N} {B B' : Base N} {v : Normal}
  {a b c r s t ε δ μ h C M : ℝ} {φ ψ u w p q z : Field N} {F G R U : Family N}
  {x y : E N} {J : Finset ℕ}
open Shell ShellInvariant ShellLevels RadialGround SeedEstimate
variable {χ η f g : Line} {I : ℝ} {D : Built v (0 : Field N) R} {H : Built v (seed N k I χ) U}
  {hd : Geometry ((shell N).mean p)} {hN : 2 ≤ N}


def meanBase (hd : Geometry ((shell N).mean p)) : Base N := ⟨_,hd⟩

structure Ready (p : Field N) (k : ℕ) (U R : Family N) (C h : ℝ) : Prop
    extends SeedEstimate.Bounds p k U R C h where
  positive : 0 < C
  small : h ≤ 1
  error_le : C*h^(k+1) ≤ h^3*h^N
  left : Sparse (shell N) h (R h)
  right : Sparse ((shell N).mean p) h (U h)

lemma ready (hN : 3 ≤ N) (hv : Calibrated v) (hk : SeedOK v N k I χ)
    (H : Built v (seed N k I χ) U) (D : Built v (0 : Field N) R) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), Ready (seed N k I χ) k U R C h := by
  obtain ⟨C,hC,he⟩ := bounds hN hv hk H D
  have hd := seed_geometry (by omega) hk
  have ht := geometry (N := N) (by omega)
  have hn := hk.1
  refine ⟨C,hC,?_⟩
  filter_upwards [he,RefBuild.small,small_error C (show N+3 ≤ k by omega),
    sparse (by omega) ht (D.reference hv ht),sparse (by omega) hd (H.reference hv hd)]
    with h he hh hs ha hb
  exact ⟨he,hC,hh.2.le,hs,ha,hb⟩

namespace Ready
variable (T : Ready p k U R C h)
include T

lemma from_seed (A : Resolution (RadialGround.base N hN) h (R h))
    (hm : Mode ((shell N).mean p) h (U h) b φ) (hb : b ≤ 1) :
    Quasi (RadialGround.base N hN) h R b φ (C*h^(k+1)) := by
  refine into_quasi (d := (shell N).mean p) (F := U) rfl A.reg hm ?_
  rw [flip_norm]
  exact T.seed _ _ hm hb

lemma to_seed (A' : Resolution (meanBase hd) h (U h))
    (hm : Mode (shell N) h (R h) b φ) (hb : b ≤ 1) :
    Quasi (meanBase hd) h U b φ (C*h^(k+1)) :=
  into_quasi (d := shell N) (F := R) rfl A'.reg hm (T.base _ _ hm hb)

lemma close (A : Resolution (RadialGround.base N hN) h (R h))
    (A' : Resolution (meanBase hd) h (U h)) (hi : min (A.val i) (A'.val i) ≤ 1) :
    |A'.val i - A.val i| ≤ h^3 := by
  have ha : 0 ≤ h^3 := pow_nonneg A.pos.le _
  have h₁ := one_sided A A' rfl T.left (fun _ _ => T.to_seed A') T.small T.error_le (i := i)
  have h₂ := one_sided A' A rfl T.right (fun _ _ => T.from_seed A) T.small T.error_le (i := i)
  rcases min_le_iff.mp hi with hi|hi
  · specialize h₁ hi
    by_cases hj : A'.val i ≤ 1
    · exact abs_le.mpr ⟨by linarith [h₂ hj],by linarith⟩
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  specialize h₂ hi
  by_cases hj : A.val i ≤ 1
  · exact abs_le.mpr ⟨by linarith,by linarith [h₁ hj]⟩
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end Ready


end Corner.ShellPerturb
