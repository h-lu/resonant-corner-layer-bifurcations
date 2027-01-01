module
public import Resonant.FixedPointTheorems.brouwer
public import Corner.Waves

@[expose] public noncomputable section
namespace Corner.BallZero
open Set Filter Topology Metric
open scoped Classical RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 400000
variable {k : ℕ} {x y : E k} {F G : E k → E k} {a b c t r ε : ℝ}

abbrev disk (k : ℕ) := closedBall (0 : E k) 1

def UnitDegree (F : E k → E k) :=
  ∃ H : ℝ → E k → E k, ContinuousOn (Function.uncurry H) (Icc 0 1 ×ˢ disk k) ∧
    ∀ x ∈ disk k, H 0 x = F x ∧ H 1 x = x ∧ (‖x‖ = 1 → ∀ t ∈ Icc 0 1, H t x ≠ 0)

lemma fixed (hc : ContinuousOn F (disk k)) (hb : ∀ x, ‖x‖ = 1 → F x = x) :
    ∃ x ∈ disk k, F x = 0 := by
  by_contra! hn
  let g (x : E k) := -(‖F x‖⁻¹ • F x)
  have ng (x) (hx : x ∈ disk k) : ‖g x‖ = 1 := by
    unfold g
    rw [norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hn x hx))]
  have cg : ContinuousOn g (disk k) :=
    ((hc.norm.inv₀ fun x hx => norm_ne_zero_iff.mpr (hn x hx)).smul hc).neg
  let f : C(disk k, disk k) :=
    ⟨fun x => ⟨g x, mem_closedBall_zero_iff.mpr (ng x x.property).le⟩,
      cg.domRestrict.subtype_mk _⟩
  obtain ⟨x,hx⟩ := brouwer_fixed_point (disk k) (convex_closedBall ..)
    (isCompact_closedBall ..) ⟨0, mem_closedBall_self (by norm_num)⟩ f
  have he : g x = x := congrArg Subtype.val hx
  have h : ‖(x : E k)‖ = 1 := he ▸ ng x x.property
  unfold g at he
  rw [hb _ h, h, inv_one, one_smul] at he
  have h0 : (x : E k) = 0 := by
    have h2 : (2 : ℝ) • (x : E k) = 0 := by
      rw [two_smul, ← neg_eq_iff_add_eq_zero]; exact he
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  simp [h0] at h

def scale (x : E k) := max 1 (2*‖x‖)
def radial (x : E k) := (2 / scale x) • x

lemma one_le (x : E k) : 1 ≤ scale x := le_max_left _ _
lemma pos (x : E k) : 0 < scale x := lt_of_lt_of_le zero_lt_one (one_le x)
lemma maps (x : E k) (hx : x ∈ disk k) : (scale x - 1, radial x) ∈ Icc (0:ℝ) 1 ×ˢ disk k := by
  have hs := pos x
  refine ⟨⟨sub_nonneg.mpr (one_le x), sub_le_iff_le_add.mpr (max_le (by norm_num) ?_)⟩,
    mem_closedBall_zero_iff.mpr ?_⟩
  · linarith [mem_closedBall_zero_iff.mp hx]
  · unfold radial
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), div_mul_eq_mul_div,
      div_le_iff₀ hs, one_mul]
    exact le_max_right _ _

lemma radial_eq (hx : 1 < scale x) : ‖radial x‖ = 1 := by
  have hs := pos x
  rw [radial, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
    div_mul_eq_mul_div, div_eq_iff hs.ne', one_mul]
  exact (max_eq_right ((lt_max_iff.mp hx).resolve_left (lt_irrefl _)).le).symm

lemma UnitDegree.zero (h : UnitDegree F) : ∃ x ∈ disk k, F x = 0 := by
  obtain ⟨H, hc, h⟩ := h
  have cs : Continuous (scale (k := k)) := by unfold scale; fun_prop
  have cr : Continuous (radial (k := k)) :=
    (continuous_const.div cs (fun x => (pos x).ne')).smul continuous_id
  obtain ⟨x, hx, he⟩ := fixed (hc.comp (((cs.sub continuous_const).prodMk cr).continuousOn) maps)
    (fun x hx => by
      have hs : scale x = 2 := by norm_num [scale, hx]
      have hr : radial x = x := by norm_num [radial, hs]
      simpa [Function.comp, Function.uncurry, hs, hr, show (2:ℝ)-1=1 by norm_num] using
        (h x (mem_closedBall_zero_iff.mpr hx.le)).2.1)
  change H (scale x - 1) (radial x) = 0 at he
  obtain ⟨ht, hy⟩ := maps x hx
  rcases (one_le x).eq_or_lt with e | e
  · rw [← e, sub_self, (h _ hy).1] at he
    exact ⟨_,hy,he⟩
  exact ((h _ hy).2.2 (radial_eq e) _ ht he).elim

end Corner.BallZero
