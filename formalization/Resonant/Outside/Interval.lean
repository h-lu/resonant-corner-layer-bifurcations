module
public import Resonant.Outside.Inverse

/-! The shifted and clipped reaction is a strict L² contraction
after inversion on any positive ordered pair of barriers. -/
@[expose] public noncomputable section
namespace Corner.Outside
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti Physical
open scoped ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
variable {N : ℕ} {d : Data N} {h : ℝ} {u v : Field N}
set_option maxHeartbeats 900000
open Nonlinear
variable {c C : ℝ} {U : Field N}
variable {x y : E N} {K R : ℝ}
variable {a b : ℝ} {l : Field N}

structure Barriers (d : Data N) (h a b : ℝ) (l u : Field N) : Prop where
  hp : 0 < h
  ap : 0 < a
  ab : a ≤ b
  low : ClassicalField d l
  high : ClassicalField d u
  order : ∀ x ∈ d.closed, l x ≤ u x
  floor : ∀ x ∈ d.closed, a ≤ l x - d.p x
  ceiling : ∀ x ∈ d.closed, u x - d.p x ≤ b
  sub : ∀ x ∈ d.Ω, Corner.F d h l x ≤ 0
  supersol : ∀ x ∈ d.Ω, 0 ≤ Corner.F d h u x

def clip (l u t : ℝ) := min (max t l) u

lemma clip_bound {l u : ℝ} (hl : l ≤ u) (t : ℝ) : clip l u t ∈ Icc l u :=
  ⟨le_min (le_max_right _ _) hl,min_le_right ..⟩

lemma clip_lip (l u t r : ℝ) : |clip l u t - clip l u r| ≤ |t-r| := by
  have h := abs_max_sub_max_le_abs (-max t l) (-max r l) (-u)
  have hn (x : ℝ) : max (-x) (-u) = -min x u := by
    rcases le_total x u with h | h
    · rw [max_eq_left (neg_le_neg h),min_eq_left h]
    · rw [max_eq_right (neg_le_neg h),min_eq_right h]
  rw [hn,hn,neg_sub_neg,abs_sub_comm,neg_sub_neg,abs_sub_comm (max r l)] at h
  exact h.trans (abs_max_sub_max_le_abs _ _ _)

def shifted (d : Data N) (b : ℝ) (x : E N) (t : ℝ) :=
  2*b*t + (d.q x)^2 - (t - d.p x)^2

namespace Barriers
variable (s : Barriers d h a b l u) (hd : Geometry d)
include s

def op : Operator hd where
  k := h^3
  V := fun _ => 2*b
  δ := 2*b
  kp := pow_pos s.hp _
  dp := mul_pos two_pos (s.ap.trans_le s.ab)
  cont := continuousOn_const
  gap := fun _ _ => le_rfl

lemma coeff (hx : x ∈ d.closed) {t r : ℝ} (ht : t ∈ Icc (l x) (u x))
    (hr : r ∈ Icc (l x) (u x)) :
    2*b-(t-d.p x)-(r-d.p x) ∈ Icc 0 (2*b-2*a) := by
  have h := s.floor x hx
  have k := s.ceiling x hx
  exact ⟨by linarith [ht.2,hr.2],by linarith [ht.1,hr.1]⟩

lemma bounds (hx : x ∈ d.closed) (t : ℝ) :
    shifted d b x (clip (l x) (u x) t) ∈ Icc (shifted d b x (l x)) (shifted d b x (u x)) := by
  have ho := s.order x hx
  have hc := clip_bound ho t
  constructor
  · have h := (s.coeff hx hc (left_mem_Icc.mpr ho)).1
    unfold shifted
    linarith only [mul_nonneg h (sub_nonneg.mpr hc.1)]
  · have h := (s.coeff hx (right_mem_Icc.mpr ho) hc).1
    unfold shifted
    linarith only [mul_nonneg h (sub_nonneg.mpr hc.2)]

include hd
omit s in
lemma mean_cont : ContinuousOn d.p d.closed :=
  fun _ hx => (hd.mean_smooth _ hx).continuousAt.continuousWithinAt

omit s in
lemma gap_cont : ContinuousOn d.q d.closed :=
  fun _ hx => (hd.gap_smooth _ hx).continuousAt.continuousWithinAt

omit s in
lemma shifted_cont (hv : ClassicalField d v) :
    ContinuousOn (fun x => shifted d b x (v x)) d.closed :=
  ((continuousOn_const.mul (classical_cont hv)).add ((gap_cont hd).pow 2)).sub
    (((classical_cont hv).sub (mean_cont hd)).pow 2)

lemma mem (f : H d) :
    MemLp (fun x => shifted d b x (clip (l x) (u x) (f x))) 2 (volume.restrict d.Ω) := by
  have := hd.finite
  let B x := |shifted d b x (l x)| + |shifted d b x (u x)|
  have hb : ContinuousOn B d.closed :=
    (shifted_cont hd s.low).abs.add (shifted_cont hd s.high).abs
  obtain ⟨R,hR⟩ := hd.compact.exists_bound_of_continuousOn hb
  refine MemLp.of_bound ?_ R ?_
  · have h₁ := (boundedLp hd (classical_cont s.low)).aestronglyMeasurable
    have h₂ := (boundedLp hd (classical_cont s.high)).aestronglyMeasurable
    have h₃ := (boundedLp hd (gap_cont hd)).aestronglyMeasurable
    have h₄ := (boundedLp hd (mean_cont hd)).aestronglyMeasurable
    have hc : AEStronglyMeasurable (fun x => clip (l x) (u x) (f x)) (volume.restrict d.Ω) :=
      ((Lp.aestronglyMeasurable f).sup h₁).inf h₂
    simp only [shifted,sq]
    exact ((hc.const_mul _).add (h₃.mul h₃)).sub ((hc.sub h₄).mul (hc.sub h₄))
  · filter_upwards [ae_restrict_mem hd.isOpen.measurableSet] with x hx
    obtain ⟨h₁,h₂⟩ := s.bounds (subset_closure hx) (f x)
    refine le_trans ?_ (hR x (subset_closure hx))
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_le]
    apply And.intro
    · exact le_trans (neg_le.mpr ((neg_le_abs _).trans
        ((le_add_of_nonneg_right (abs_nonneg _)).trans (le_abs_self _)))) h₁
    · exact h₂.trans ((le_abs_self _).trans
        ((le_add_of_nonneg_left (abs_nonneg _)).trans (le_abs_self _)))

def T (f : H d) : H d := (s.mem hd f).toLp _

lemma T_eq (f : H d) :
    ⇑(s.T hd f) =ᵐ[volume.restrict d.Ω] fun x => shifted d b x (clip (l x) (u x) (f x)) :=
  (s.mem hd f).coeFn_toLp

lemma lip (f g : H d) : ‖s.T hd f - s.T hd g‖ ≤ (2*b-2*a)*‖f-g‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [ae_restrict_mem hd.isOpen.measurableSet,s.T_eq hd f,s.T_eq hd g,
    Lp.coeFn_sub (s.T hd f) (s.T hd g),Lp.coeFn_sub f g] with x hx hf hg hsub hsub'
  rw [hsub,hsub',Pi.sub_apply,Pi.sub_apply,hf,hg,Real.norm_eq_abs,Real.norm_eq_abs]
  have ho := s.order x (subset_closure hx)
  have hc := s.coeff (subset_closure hx) (clip_bound ho (f x)) (clip_bound ho (g x))
  refine le_trans ?_ (mul_le_mul hc.2 (clip_lip (l x) (u x) _ _) (abs_nonneg _) (hc.1.trans hc.2))
  rw [← abs_of_nonneg hc.1,← abs_mul]
  exact le_of_eq (congrArg abs (by unfold shifted; ring))

end Barriers
end Corner.Outside
