module
public import Resonant.Outside.Prepared

/-! Construction of a uniform positive upper displacement, with no
hypotheses on existence or asymptotic expansions of layer branches. -/
@[expose] public noncomputable section
namespace Corner.Outside
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti Physical
open scoped ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
variable {N : ℕ} {d : Data N} {hd : Geometry d} {h : ℝ} {u v : Field N}
variable {z w : Space hd} {F : Field N}
set_option maxHeartbeats 900000
open Nonlinear
variable {c C : ℝ} {U : Field N}
variable {x y : E N} {K R : ℝ}
variable {p g : Field N} {a m M A : ℝ}

def barrier (p g : Field N) (h A : ℝ) := p + A • rounded h g

namespace Prepared
variable (s : Prepared d p g a m M)
include s

lemma classical (hh : 0 < h) (A : ℝ) : ClassicalField d (barrier p g h A) := by
  have hg := rounded.classical hh s.gap
  refine ⟨fun _ hx => (s.mean.1 _ hx).add (contDiffAt_const.smul (hg.1 _ hx)),?_⟩
  intro x hx e he
  have hx' := frontier_subset_closure hx
  have hp := (s.mean.1 _ hx').differentiableAt (by decide)
  have hr := (hg.1 _ hx').differentiableAt (by decide)
  rw [barrier,fderiv_add hp (hr.const_smul A),fderiv_const_smul hr,add_apply,smul_apply,
    s.mean.2 _ hx _ he,hg.2 _ hx _ he,smul_zero,add_zero]

lemma residual (hh : 0 < h) (hx : x ∈ d.closed) (A : ℝ) :
    Corner.F d h (barrier p g h A) x =
      -(h^3)*(Lap p x + A*(h^2 * ‖gradient g x‖^2 / (rounded h g x)^3 +
      (g x/rounded h g x)*Lap g x)) +
        (p x-d.p x + A*rounded h g x)^2 - |d.q x|^2 := by
  have hg := rounded.reg hh (s.gap.1 _ hx)
  have hl : Lap (barrier p g h A) x = Lap p x + A*Lap (rounded h g) x := by
    have hr : ContDiffAt ℝ 2 (A • rounded h g) x := contDiffAt_const.smul hg
    rw [Lap,barrier,(s.mean.1 _ hx).laplacian_add hr,InnerProductSpace.laplacian_smul A hg,
      smul_eq_mul]
    rfl
  rw [Corner.F,hl,rounded.lap hh (s.gap.1 _ hx),sq_abs]
  simp only [barrier,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma gap_bound (h : ℝ) (x : E N) : |d.q x| ≤ 2*rounded h g x :=
  (s.compare x).1.trans (mul_le_mul_of_nonneg_left (rounded.abs_le _ _ _) two_pos.le)

lemma low (hh : 0 < h) (hm : h ≤ m) (hs : 2*M*h ≤ a^2) (hx : x ∈ d.closed) :
    Corner.F d h (barrier p g h a) x ≤ 0 := by
  rw [s.residual hh hx]
  refine low_sign hh (abs_nonneg _) s.mp s.Mp s.ap s.small s.ratio hs
    (rounded.le hh _ _) (s.gap_bound ..)
    ((rounded.upper hh _ _).trans (add_le_add le_rfl (s.compare x).2))
    (s.meanErr x) (s.bound _ hx).1 (s.bounded_term hh hx) (sq_nonneg _) ?_
  intro h
  linarith [s.transv x hx]

lemma high (hh : 0 < h) (h₁ : h ≤ 1) (hx : x ∈ d.closed) :
    0 ≤ Corner.F d h (barrier p g h (32*(M+1))) x := by
  rw [s.residual hh hx]
  exact high_sign hh h₁ (abs_nonneg _) s.Mp s.ap s.small (rounded.le hh _ _)
    (s.gap_bound ..) (s.meanErr x) (s.bound _ hx).1 (s.bounded_term hh hx) (s.bound _ hx).2.2 rfl

lemma lower (hh : 0 < h) (x : E N) :
    a/2*h ≤ barrier p g h a x - d.p x := by
  have h := (size_bounds s.ap (s.meanErr x) (s.gap_bound h x) (rounded.pos hh _ _).le le_rfl).1
  simp only [barrier,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linarith only [h,mul_le_mul_of_nonneg_left (rounded.le hh g x) (half_pos s.ap).le]

lemma upper (hh : 0 < h) (x : E N) (hA : a ≤ A) :
    barrier p g h A x - d.p x ≤ 4*A*(h+|d.q x|) := by
  have hu := (size_bounds s.ap (s.meanErr x) (s.gap_bound h x) (rounded.pos hh _ _).le hA).2
  have hr := (rounded.upper hh g x).trans (add_le_add le_rfl (s.compare x).2)
  have hp := s.ap.trans_le hA
  simp only [barrier,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linarith only [hu,mul_le_mul_of_nonneg_left hr hp.le,mul_pos hp hh]

lemma solve (hd : Geometry d) : ∀ᶠ h in 𝓝[>] (0:ℝ),
    ∃ U, Upper d h (a/2) (4*(32*(M+1))) U := by
  let A := 32*(M+1)
  have hA : a ≤ A := by unfold A; linarith [s.small,s.Mp]
  have hp := s.ap.trans_le hA
  filter_upwards [s.eventual_small] with h hs
  obtain ⟨hh,h₁,hm,h₂⟩ := hs
  have hl := s.classical hh a
  have hu := s.classical hh A
  have ho (x : E N) : barrier p g h a x ≤ barrier p g h A x :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_right hA (rounded.pos hh g x).le)
  obtain ⟨b,hb⟩ := hd.compact.exists_bound_of_continuousOn
    ((classical_cont hu).sub (Barriers.mean_cont hd))
  have ht : Barriers d h (a/2*h) (max (a/2*h) b) (barrier p g h a) (barrier p g h A) := by
    refine ⟨hh,mul_pos (half_pos s.ap) hh,le_max_left ..,hl,hu,fun x _ => ho x,
      fun x _ => s.lower hh x,?_,fun _ hx => s.low hh hm h₂ (subset_closure hx),
      fun _ hx => s.high hh h₁ (subset_closure hx)⟩
    intro x hx
    exact (le_abs_self _).trans ((hb x hx).trans (le_max_right ..))
  obtain ⟨U,hU,he⟩ := ht.solution hd
  exact ⟨U,hU,half_pos s.ap,mul_pos (by norm_num) hp,
    fun x hx => (s.lower hh x).trans (sub_le_sub (he x hx).1 le_rfl),
    fun x hx => (sub_le_sub (he x hx).2 le_rfl).trans (s.upper hh x hA)⟩

end Prepared

lemma upper_exists (hd : Geometry d) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ U, Upper d h c C U := by
  obtain ⟨p,g,a,m,M,s⟩ := prepared hd
  have hm := s.Mp
  exact ⟨a/2,half_pos s.ap,4*(32*(M+1)),by positivity,s.solve hd⟩

end Corner.Outside
