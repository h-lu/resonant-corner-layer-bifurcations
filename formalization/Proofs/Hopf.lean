module
public import Proofs.Comparison

/-!
A local Gaussian annulus barrier for Δu ≤ M u. The constant M is only
needed on a single ball. This is the localization needed for confining
potentials. Compare OpenAI Math's AllenCahn/StrongMaximum.lean.
-/
@[expose] public noncomputable section
namespace Tangential
open Set Filter Topology
open scoped ContDiff

def barrier (y : Pt) (a r : ℝ) : Field :=
  fun x => Real.exp (-a * rad2 y x) - Real.exp (-a * r)

lemma smooth_barrier (y : Pt) (a r : ℝ) : ContDiff ℝ 2 (barrier y a r) := by
  have hc := (smooth_rad2 y).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)
  exact ((contDiff_const.mul hc).exp).sub contDiff_const

lemma dx_barrier (y : Pt) (a r : ℝ) : dx (barrier y a r) =
    fun x => Real.exp (-a * rad2 y x) * (-a * (2*(x.1-y.1))) := by
  funext x
  exact ((((d_rad2_x y x).const_mul (-a)).exp).sub_const (Real.exp (-a*r))).deriv

lemma dy_barrier (y : Pt) (a r : ℝ) : dy (barrier y a r) =
    fun x => Real.exp (-a * rad2 y x) * (-a * (2*(x.2-y.2))) := by
  funext x
  exact ((((d_rad2_y y x).const_mul (-a)).exp).sub_const (Real.exp (-a*r))).deriv

lemma lap_barrier (y : Pt) (a r : ℝ) (x : Pt) :
    lap (barrier y a r) x = (4*a^2 * rad2 y x - 4*a) * Real.exp (-a * rad2 y x) := by
  have d1 := ((d_rad2_x y x).const_mul (-a)).exp
  have d2 := ((d_rad2_y y x).const_mul (-a)).exp
  have h (s t : ℝ) : HasDerivAt (fun z => -a * (2*(z-t))) (-a*2) s := by
    simpa using ((((hasDerivAt_id' s).sub_const t).const_mul 2).const_mul (-a))
  rw [lap, dx_barrier, dy_barrier, Pi.add_apply]
  unfold dx dy
  rw [(d1.fun_mul (h x.1 y.1)).deriv,(d2.fun_mul (h x.2 y.2)).deriv]
  dsimp [rad2]
  ring

lemma barrier_large {r M : ℝ} (hr : 0 < r) (hM : 0 < M) (y : Pt) :
    ∃ a : ℝ, 0 < a ∧ ∀ x, r/2 ≤ rad2 y x →
      M * barrier y a r x ≤ lap (barrier y a r) x := by
  let a := max 1 ((M+4)/(2*r))
  have ha : 1 ≤ a := le_max_left _ _
  have ha' : 0 < a := by linarith
  have h : M+4 ≤ a*(2*r) := (div_le_iff₀ (by positivity : 0 < 2*r)).mp (le_max_right _ _)
  refine ⟨a,ha',fun x hx => ?_⟩
  have hk : M ≤ 4*a^2*rad2 y x - 4*a := by
    nlinarith [mul_le_mul_of_nonneg_right h ha'.le,
      mul_le_mul_of_nonneg_left ha hM.le, mul_le_mul_of_nonneg_left hx (sq_nonneg a)]
  rw [lap_barrier,barrier]
  refine le_trans (mul_le_mul_of_nonneg_left (sub_le_self _ (Real.exp_pos _).le) hM.le) ?_
  exact mul_le_mul_of_nonneg_right hk (Real.exp_pos _).le

lemma annulus_barrier {f : Field} {y : Pt} {r M : ℝ} (hr : 0 < r) (hM : 0 < M)
    (hf : ContDiff ℝ 2 f)
    (h₀ : ∀ x, rad2 y x ≤ r → 0 ≤ f x) (hp : ∀ x, rad2 y x < r → 0 < f x)
    (he : ∀ x, rad2 y x < r → lap f x ≤ M * f x) :
    ∃ a ε : ℝ, 0 < a ∧ 0 < ε ∧ ∀ x, rad2 y x ≤ r → ε * barrier y a r x ≤ f x := by
  obtain ⟨a,ha,hbar⟩ := barrier_large hr hM y
  obtain ⟨q,hq,hmin⟩ := (compact_rad2 y (r/2)).exists_isMinOn
    ⟨y,by simp; positivity⟩ hf.continuous.continuousOn
  let ε := f q
  have hε : 0 < ε := hp q (lt_of_le_of_lt hq (by linarith : r/2 < r))
  let F := f - ε • barrier y a r
  have hF : ContDiff ℝ 2 F := hf.sub ((smooth_barrier y a r).const_smul ε)
  refine ⟨a,ε,ha,hε,?_⟩
  suffices ht : ∀ x, rad2 y x ≤ r → 0 ≤ F x by
    exact fun x hx => sub_nonneg.mp (ht x hx)
  obtain ⟨z,hz,hzmin⟩ := (compact_rad2 y r).exists_isMinOn
    ⟨y,by simpa using hr.le⟩ hF.continuous.continuousOn
  change rad2 y z ≤ r at hz
  suffices ht : 0 ≤ F z from fun x hx => ht.trans (hzmin hx)
  by_cases hs : rad2 y z ≤ r/2
  · have b : barrier y a r z ≤ 1 := by
      apply le_trans (sub_le_self _ (Real.exp_pos _).le)
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (rad2_nonneg _ _))
    exact sub_nonneg.mpr ((mul_le_of_le_one_right hε.le b).trans (hmin hs))
  rcases hz.eq_or_lt with h|h
  · simpa [F,barrier,h] using (h₀ z h.le)
  have hm : IsLocalMin F z := hzmin.isLocalMin
    ((smooth_rad2 y).continuous.continuousAt.eventually (ge_mem_nhds h))
  have hd := lap_nonneg hF.continuous.continuousAt hm
  dsimp only [F] at hd
  rw [lap_sub hf.contDiffAt (show ContDiffAt ℝ 2 (ε • barrier y a r) z from
      ((smooth_barrier y a r).const_smul ε).contDiffAt),
      lap_smul, Pi.smul_apply, smul_eq_mul] at hd
  refine sub_nonneg.mpr (le_of_mul_le_mul_left ?_ hM)
  change M * (ε * barrier y a r z) ≤ M * f z
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (hbar z (le_of_not_ge hs)) hε.le).trans
    ((sub_nonneg.mp hd).trans (he z h))

/-- One-sided comparison at the contact point. -/
theorem hopf {f : Field} {y z : Pt} {M : ℝ} (hM : 0 < M)
    (hf : ContDiff ℝ 2 f) (hz : f z = 0) (hne : z ≠ y)
    (h₀ : ∀ x, rad2 y x ≤ rad2 y z → 0 ≤ f x)
    (hp : ∀ x, rad2 y x < rad2 y z → 0 < f x)
    (he : ∀ x, rad2 y x < rad2 y z → lap f x ≤ M * f x) :
    0 < fderiv ℝ f z (y-z) := by
  let r := rad2 y z
  have hr : 0 < r := rad2_pos hne
  obtain ⟨a,ε,ha,hε,hbar⟩ := annulus_barrier hr hM hf h₀ hp he
  let u := fun t : ℝ => z + t • (y-z)
  have hu : u 0 = z := by simp [u]
  have hu' : HasDerivAt u (y-z) 0 := by
    simpa [u] using ((hasDerivAt_const (0 : ℝ) z).fun_add ((hasDerivAt_id' (0 : ℝ)).smul_const (y-z)))
  have hrad : ∀ t : ℝ, rad2 y (u t) = (1-t)^2*r := by
    intro t
    change (z.1+t*(y.1-z.1)-y.1)^2+(z.2+t*(y.2-z.2)-y.2)^2 = (1-t)^2*((z.1-y.1)^2+(z.2-y.2)^2)
    ring
  have hd : HasDerivAt (f ∘ u) (fderiv ℝ f z (y-z)) 0 := by
    have h := ((hf.differentiable (by norm_num)) (u 0)).hasFDerivAt.comp_hasDerivAt 0 hu'
    rwa [hu] at h
  let v : Line := fun t => ε * (Real.exp (-a * ((1-t)^2*r)) - Real.exp (-a*r))
  have hder : HasDerivAt v (ε * (Real.exp (-a*r) * (-a * ((2 * (-1)) * r)))) 0 := by
    simpa only [v, sub_zero, one_pow, one_mul, mul_one, Nat.cast_ofNat, Nat.reduceSub, pow_one] using
      ((((((hasDerivAt_id' (0 : ℝ)).const_sub 1).fun_pow 2).mul_const r).const_mul (-a)).exp.sub_const (Real.exp (-a*r))).const_mul ε
  have hlim := (hd.fun_sub hder).tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0)
  have hsign : 0 ≤ fderiv ℝ f z (y-z) -
      ε * (Real.exp (-a*r) * (-a * ((2 * (-1)) * r))) := by
    apply ge_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one' ℝ))] with t ht ht'
    change 0 < t at ht
    change t < 1 at ht'
    have hl : rad2 y (u t) ≤ r := by
      rw [hrad]
      exact mul_le_of_le_one_left hr.le (by nlinarith)
    have hs := hbar (u t) hl
    rw [barrier,hrad] at hs
    rw [slope_def_field]
    have hv : v 0 = 0 := by simp [v]
    simp only [Function.comp_apply,hu,hz,hv,sub_zero]
    exact div_nonneg (sub_nonneg.mpr hs) ht.le
  have hpos : 0 < -a * ((2 * (-1)) * r) := by nlinarith
  exact lt_of_lt_of_le (mul_pos hε (mul_pos (Real.exp_pos _) hpos)) (sub_nonneg.mp hsign)

theorem strong_minimum {f V : Field} (hf : ContDiff ℝ 2 f) (hV : Continuous V)
    (h₀ : ∀ x, 0 ≤ f x) (he : ∀ x, lap f x ≤ V x * f x) :
    f = 0 ∨ ∀ x, 0 < f x := by
  by_cases hz : ∃ z, f z = 0
  · left
    obtain ⟨z,hz⟩ := hz
    funext y
    change f y = 0
    by_contra hy
    let S := {x | f x = 0} ∩ {x | rad2 y x ≤ rad2 y z}
    have hc : IsCompact S :=
      (compact_rad2 y _).inter_left (isClosed_eq hf.continuous continuous_const)
    obtain ⟨p,hp,hmin⟩ := hc.exists_isMinOn ⟨z,hz,show rad2 y z ≤ rad2 y z from le_rfl⟩ (smooth_rad2 y).continuous.continuousOn
    have hp0 : f p = 0 := hp.1
    have hne : p ≠ y := by rintro rfl; contradiction
    have hr : 0 < rad2 y p := rad2_pos hne
    have hstrict : ∀ x, rad2 y x < rad2 y p → 0 < f x := by
      intro x hx
      refine (h₀ x).lt_of_ne ?_
      intro h
      exact hx.not_ge (hmin ⟨h.symm,hx.le.trans hp.2⟩)
    obtain ⟨q,_,hq⟩ := (compact_rad2 y (rad2 y p)).exists_isMaxOn
      ⟨y,by simpa using hr.le⟩ hV.continuousOn
    have hupper : ∀ x, rad2 y x < rad2 y p → lap f x ≤ (max 1 (V q)) * f x := by
      intro x hx
      exact (he x).trans (mul_le_mul_of_nonneg_right ((hq hx.le).trans (le_max_right _ _)) (h₀ x))
    have hh := hopf (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hf hp0 hne
      (fun x _ => h₀ x) hstrict hupper
    have hm : IsLocalMin f p := Filter.Eventually.of_forall fun x => hp0.le.trans (h₀ x)
    rw [hm.fderiv_eq_zero] at hh
    exact lt_irrefl (0 : ℝ) hh
  · exact Or.inr (fun x => (h₀ x).lt_of_ne fun h => hz ⟨x,h.symm⟩)

end Tangential
