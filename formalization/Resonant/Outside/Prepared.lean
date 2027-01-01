module
public import Resonant.Outside.Rounding
public import Resonant.Outside.Signs

/-! Choice of coefficients and constants independent of the positive
small parameter. The minimum of |q| plus the squared modified gradient
is taken on the full closure. -/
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
variable {p g : Field N} {a m M : ℝ}

structure Prepared (d : Data N) (p g : Field N) (a m M : ℝ) : Prop where
  mean : ClassicalField d p
  gap : ClassicalField d g
  mp : 0 < m
  ap : 0 < a
  Mp : 0 < M
  small : a ≤ 1/16
  ratio : 999*a ≤ m
  meanErr : ∀ x, |p x-d.p x| ≤ (a/4)*|d.q x|
  gapErr : ∀ x, |g x-d.q x| ≤ (1/2)*|d.q x|
  bound : ∀ x ∈ d.closed, |Lap p x| ≤ M ∧ |Lap g x| ≤ M ∧ ‖gradient g x‖^2 ≤ M
  transv : ∀ x ∈ d.closed, 2*m ≤ |d.q x| + ‖gradient g x‖^2

lemma prepared (hd : Geometry d) : ∃ p g a m M, Prepared d p g a m M := by
  obtain ⟨g,hg,heg,heq⟩ := corrected hd hd.gap_smooth (by norm_num : (0:ℝ) < 1/2)
  have hgrad : ContinuousOn (fun x => ‖gradient g x‖^2) d.closed :=
    (grad_cont (u := g) fun _ hx => (hg.1 _ hx).of_le (by decide)).norm.pow 2
  let f := fun x => |d.q x| + ‖gradient g x‖^2
  have hf : ContinuousOn f d.closed := (Barriers.gap_cont hd).abs.add hgrad
  obtain ⟨y,hy,hmin⟩ := hd.compact.exists_isMinOn hd.interior_nonempty.closure hf
  have hm : 0 < f y := by
    by_cases h : d.q y = 0
    · have hs : y ∈ d.surface := ⟨hy,h⟩
      have he : gradient g y = gradient d.q y := by
        rw [gradient,gradient,(heq y hs).fderiv_eq]
      unfold f
      rw [he]
      exact add_pos_of_nonneg_of_pos (abs_nonneg _) (sq_pos_of_pos (hd.positive y hs))
    exact add_pos_of_pos_of_nonneg (abs_pos.mpr h) (sq_nonneg _)
  let a := min (1/16:ℝ) (f y/2000)
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨p,hp,hep,_⟩ := corrected hd hd.mean_smooth (show 0 < a/4 by positivity)
  obtain ⟨M,hM⟩ := hd.compact.exists_bound_of_continuousOn
    (((lap_cont hp.1).abs.add (lap_cont hg.1).abs).add hgrad)
  refine ⟨p,g,a,f y/2,max 1 M,hp,hg,by positivity,ha,by positivity,min_le_left ..,?_,
    hep,heg,?_,?_⟩
  · linarith [show a ≤ f y/2000 from min_le_right ..]
  · intro x hx
    have h := (hM x hx).trans (le_max_right 1 M)
    rw [Real.norm_eq_abs] at h
    have h₀ := abs_nonneg (Lap p x)
    have h₁ := abs_nonneg (Lap g x)
    have h₂ := sq_nonneg ‖gradient g x‖
    change abs (|Lap p x| + |Lap g x| + ‖gradient g x‖^2) ≤ max 1 M at h
    rw [abs_of_nonneg (by positivity)] at h
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro x hx
    rw [mul_div_cancel₀ _ two_ne_zero]
    exact hmin hx

namespace Prepared
variable (s : Prepared d p g a m M)
include s

lemma compare (x : E N) : |d.q x| ≤ 2*|g x| ∧ |g x| ≤ 2*|d.q x| := by
  have h₁ : |g x|-|d.q x| ≤ |g x-d.q x| := abs_sub_abs_le_abs_sub _ _
  have h₂ := abs_sub_abs_le_abs_sub (d.q x) (g x)
  rw [abs_sub_comm] at h₂
  exact ⟨by linarith [s.gapErr x],by linarith [s.gapErr x,abs_nonneg (d.q x)]⟩

lemma bounded_term (hh : 0 < h) (hx : x ∈ d.closed) :
    |(g x/rounded h g x)*Lap g x| ≤ M := by
  rw [abs_mul,abs_div,abs_of_pos (rounded.pos hh g x)]
  exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one
    (rounded.pos hh g x)).mpr (rounded.abs_le h g x))).trans (s.bound x hx).2.1

lemma eventual_small : ∀ᶠ h in 𝓝[>] (0:ℝ),
    0 < h ∧ h ≤ 1 ∧ h ≤ m ∧ 2*M*h ≤ a^2 := by
  have hm := s.mp
  have hM := s.Mp
  have ha := s.ap
  filter_upwards [Ioo_mem_nhdsGT one_pos,Ioo_mem_nhdsGT hm,
    Ioo_mem_nhdsGT (by positivity : 0 < a^2/(2*M))] with h h₁ h₂ h₃
  exact ⟨h₁.1,h₁.2.le,h₂.2.le,by rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp h₃.2.le⟩

end Prepared
end Corner.Outside
