module
public import Proofs.Extrema
public import Proofs.Calculus

/-! Comparison without an attained supremum, on closed subsets of the plane. -/

@[expose] public noncomputable section
namespace Tangential

open Set Filter Topology
open scoped ContDiff

def rad2 (y : Pt) : Field := fun x => (x.1-y.1)^2 + (x.2-y.2)^2

lemma rad2_nonneg (y x : Pt) : 0 ≤ rad2 y x := by unfold rad2; positivity

@[simp] lemma rad2_self (y : Pt) : rad2 y y = 0 := by simp [rad2]
lemma rad2_pos {y x : Pt} (h : x ≠ y) : 0 < rad2 y x := by
  by_contra! hz
  apply h
  unfold rad2 at hz
  ext
  · nlinarith [sq_nonneg (x.2-y.2)]
  · nlinarith [sq_nonneg (x.1-y.1)]

lemma smooth_rad2 (y : Pt) : ContDiff ℝ ∞ (rad2 y) := by unfold rad2; fun_prop

lemma compact_rad2 (y : Pt) (r : ℝ) : IsCompact {x | rad2 y x ≤ r} := by
  apply (isCompact_closedBall y (Real.sqrt r)).of_isClosed_subset
  · exact isClosed_le (smooth_rad2 y).continuous continuous_const
  intro x hx
  change (x.1-y.1)^2 + (x.2-y.2)^2 ≤ r at hx
  simp only [Metric.mem_closedBall, dist_eq_norm, Prod.norm_def, Prod.fst_sub,
    Prod.snd_sub, Real.norm_eq_abs, max_le_iff]
  constructor
  · rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (x.2-y.2)])
  · rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (x.1-y.1)])

lemma d_rad2_x (y x : Pt) :
    HasDerivAt (fun t => rad2 y (t,x.2)) (2 * (x.1-y.1)) x.1 := by
  simpa [rad2] using
    ((((hasDerivAt_id' x.1).sub_const y.1).fun_pow 2).add_const ((x.2-y.2)^2))

lemma d_rad2_y (y x : Pt) :
    HasDerivAt (fun t => rad2 y (x.1,t)) (2 * (x.2-y.2)) x.2 := by
  simpa [rad2] using
    ((((hasDerivAt_id' x.2).sub_const y.2).fun_pow 2).const_add ((x.1-y.1)^2))

lemma dx_rad2 (y : Pt) : dx (rad2 y) = fun x => 2 * (x.1-y.1) :=
  funext fun x => (d_rad2_x y x).deriv

lemma dy_rad2 (y : Pt) : dy (rad2 y) = fun x => 2 * (x.2-y.2) :=
  funext fun x => (d_rad2_y y x).deriv

lemma lap_rad2 (y x : Pt) : lap (rad2 y) x = 4 := by
  rw [lap, dx_rad2, dy_rad2, Pi.add_apply]
  have h (a b : ℝ) : deriv (fun t : ℝ => 2 * (t-b)) a = 2 := by
    simp
  change deriv (fun t => 2*(t-y.1)) x.1 + deriv (fun t => 2*(t-y.2)) x.2 = 4
  rw [h,h]
  norm_num

/-- A quadratic penalty produces a true local maximum in the interior
with a value at least the prescribed positive value. -/
theorem approximate_max {S : Set Pt} (hc : IsClosed S) {f : Field} (hf : ContinuousOn f S)
    (hb : ∃ M, ∀ x ∈ S, f x ≤ M)
    (hbd : ∀ x ∈ S, x ∉ interior S → f x ≤ 0)
    {p : Pt} (hp : p ∈ S) (hp' : 0 < f p) {ε : ℝ} (he : 0 < ε) :
    ∃ x ∈ interior S, f p ≤ f x ∧ IsLocalMax (f - ε • rad2 p) x := by
  obtain ⟨M,hM⟩ := hb
  let K := {x | rad2 p x ≤ M/ε}
  let F := f - ε • rad2 p
  have hk : p ∈ K := by
    change rad2 p p ≤ M/ε
    rw [rad2_self]
    exact div_nonneg (hp'.le.trans (hM p hp)) he.le
  have hf' : ContinuousOn F (S ∩ K) :=
    (hf.mono inter_subset_left).sub
      (continuous_const.smul (smooth_rad2 p).continuous).continuousOn
  obtain ⟨x,hx,hmax⟩ := ((compact_rad2 p (M/ε)).inter_left hc).exists_isMaxOn
    ⟨p,hp,hk⟩ hf'
  have hle : f p ≤ f x - ε * rad2 p x := by
    simpa [F] using hmax (show p ∈ S ∩ K from ⟨hp,hk⟩)
  have hfx : f p ≤ f x := by
    linarith [mul_nonneg he.le (rad2_nonneg p x)]
  have hi : x ∈ interior S := by
    by_contra h
    exact (hp'.trans_le hfx).not_ge (hbd x hx.1 h)
  have hlt : rad2 p x < M/ε := by
    apply (lt_div_iff₀ he).2
    nlinarith [hM x hx.1]
  have hn : K ∈ 𝓝 x := by
    apply Filter.mem_of_superset ((smooth_rad2 p).continuous.continuousAt.eventually (gt_mem_nhds hlt))
    exact fun _ h => le_of_lt h
  exact ⟨x,hi,hfx,hmax.isLocalMax (inter_mem (mem_interior_iff_mem_nhds.mp hi) hn)⟩

theorem compare_nonpos {S : Set Pt} (hc : IsClosed S) {f : Field} (hf : ContinuousOn f S)
    (hd : ∀ x ∈ interior S, ContDiffAt ℝ 2 f x)
    (hb : ∃ M, ∀ x ∈ S, f x ≤ M)
    (hbd : ∀ x ∈ S, x ∉ interior S → f x ≤ 0)
    (hineq : ∀ a : ℝ, 0 < a → ∃ b : ℝ, 0 < b ∧
      ∀ x ∈ interior S, a ≤ f x → b ≤ lap f x) :
    ∀ x ∈ S, f x ≤ 0 := by
  intro p hp
  by_contra! h
  obtain ⟨b,hb',hstep⟩ := hineq _ h
  have he : 0 < b/8 := by positivity
  obtain ⟨x,hx,hfx,hm⟩ := approximate_max hc hf hb hbd hp h he
  have hh := hd x hx
  have hg : ContDiffAt ℝ 2 ((b/8) • rad2 p) x :=
    (((smooth_rad2 p).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).contDiffAt (x := x)).const_smul (b/8)
  have hn := lap_nonpos (f := f - (b/8) • rad2 p) (hh.continuousAt.sub hg.continuousAt) hm
  rw [lap_sub hh hg, lap_smul, Pi.smul_apply, smul_eq_mul, lap_rad2] at hn
  linarith [hstep x hx hfx]

theorem plane_nonpos {f : Field} (hf : ContDiff ℝ 2 f) (hb : BoundedField f)
    (hineq : ∀ a : ℝ, 0 < a → ∃ b : ℝ, 0 < b ∧ ∀ x : Pt, a ≤ f x → b ≤ lap f x) :
    ∀ x, f x ≤ 0 := by
  obtain ⟨M,hM⟩ := hb
  apply fun x => compare_nonpos isClosed_univ hf.continuous.continuousOn
    (fun _ _ => hf.contDiffAt) ⟨M,fun x hx => (le_abs_self _).trans (hM x hx)⟩
    (by simp) ?_ x (mem_univ x)
  simpa using hineq

end Tangential
