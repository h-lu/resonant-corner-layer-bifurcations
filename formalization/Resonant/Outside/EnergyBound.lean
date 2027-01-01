module
public import Resonant.Outside.Test

/-! A trial function on a single ball of radius h gives a bound
uniform across all upper solutions with the same upper constant. -/
public noncomputable section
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

lemma form_integral (A : Operator hd) (hz : Represents z (fieldJet v)) :
    IntegrableOn (fun x => A.k * ‖gradient v x‖ ^ 2 + A.V x * (v x)^2) d.Ω ∧
    A.form z z = ∫ x in d.Ω, A.k * ‖gradient v x‖ ^ 2 + A.V x * (v x)^2 := by
  have hG := int_inner (d := d) (Lp.memLp (G hd z)) (Lp.memLp (G hd z))
  have h := (hG.const_mul A.k).add (A.int z z)
  have he : (fun x => A.k * ⟪G hd z x,G hd z x⟫ + A.V x * J hd z x * J hd z x)
      =ᵐ[volume.restrict d.Ω] (fun x => A.k * ‖gradient v x‖ ^ 2 + A.V x * (v x)^2) := by
    filter_upwards [val hz,grad hz] with x hx hg
    rw [hg,hx,real_inner_self_eq_norm_sq]
    ring
  refine ⟨h.congr he,?_⟩
  rw [A.eval,L2.inner_def,← integral_const_mul,← integral_add (hG.const_mul A.k) (A.int z z)]
  exact integral_congr_ae he

lemma integrate_cap {f : Field N} {L : ℝ} (hd : Geometry d)
    (h : IntegrableOn f d.Ω) (hh : 0 ≤ L)
    (hi : ∀ x ∈ d.Ω, x ∈ closedBall y R → f x ≤ L)
    (ho : ∀ x ∉ closedBall y R, f x = 0) :
    (∫ x in d.Ω, f x) ≤ L * volume.real (closedBall y R) := by
  let B := closedBall y R
  have hm : MeasurableSet B := measurableSet_closedBall
  have hf : Integrable (B.indicator (fun _ => L)) :=
    (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne).integrable_indicator hm
  calc
    _ ≤ ∫ x in d.Ω, B.indicator (fun _ => L) x := by
      apply integral_mono_ae h hf.integrableOn
      filter_upwards [ae_restrict_mem hd.isOpen.measurableSet] with x hx
      by_cases hb : x ∈ B
      · rw [Set.indicator_of_mem hb]; exact hi x hx hb
      · rw [Set.indicator_of_notMem hb,ho x hb]
    _ ≤ ∫ x, B.indicator (fun _ => L) x :=
      setIntegral_le_integral hf (Eventually.of_forall (Set.indicator_nonneg fun _ _ => hh))
    _ = _ := by rw [integral_indicator hm,setIntegral_const,smul_eq_mul,mul_comm]

lemma test_form (s : Upper d h c C U) (hK : 0 < K) (hgrad : ∀ x, ‖gradient (test h y) x‖ ≤ K/h)
    (hR : 0 < R) (hg : ∀ x ∈ closedBall y h, |d.q x| ≤ R*h)
    (hz : Represents z (fieldJet (test h y))) :
    (s.op hd).form z z ≤ ((K^2+2*C*(1+R))*omega N) * h^(N+1) := by
  obtain ⟨hi,he⟩ := form_integral (s.op hd) hz
  have hp := s.pos
  have hc := s.Cp
  rw [he]
  refine (integrate_cap (L := (K^2+2*C*(1+R))*h) (y := y) (R := h) hd hi (by positivity)
    ?_ ?_).trans_eq ?_
  · intro x hx hx'
    have hl := pow_le_pow_left₀ (norm_nonneg _) (hgrad x) 2
    have hm := (s.upper x (subset_closure hx)).trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (hg x hx')) hc.le)
    have hu := pow_le_pow_left₀ (test_nonneg h y x) (test_le h y x) 2
    have hv := (s.op hd).dp.le.trans ((s.op hd).gap x (subset_closure hx))
    change 0 ≤ 2*(U x-d.p x) at hv
    change h^3 * ‖gradient (test h y) x‖ ^ 2 + 2*(U x-d.p x) * test h y x ^2 ≤ _
    have ha : h^3 * ‖gradient (test h y) x‖ ^ 2 ≤ K^2*h := by
      exact (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ h^3)).trans_eq (by field_simp)
    linarith only [ha,hm,mul_le_mul_of_nonneg_left hu hv]
  · intro x hx
    obtain ⟨hv,hg⟩ := test_outer hp hx
    simp [hv,hg]
  · rw [closed_volume _ hp.le,pow_succ]; ring

lemma interface_point (hd : Geometry d) :
    ∃ y : E N, ∃ R > 0, ∀ᶠ h in 𝓝[>] (0:ℝ),
      closedBall y h ⊆ d.Ω ∧ ∀ x ∈ closedBall y h, |d.q x| ≤ R*h := by
  obtain ⟨y,hy⟩ := hd.surface_nonempty
  obtain ⟨K,S,hS,hK⟩ := ((hd.gap_smooth y hy.1).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).exists_lipschitzOnWith
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem hS (hd.isOpen.mem_nhds (hd.surface_subset hy)))
  refine ⟨y,(K:ℝ)+1,by positivity,?_⟩
  filter_upwards [Ioo_mem_nhdsGT hr] with h hh
  have hm := (closedBall_subset_closedBall hh.2.le).trans hsub
  refine ⟨hm.trans inter_subset_right,fun x hx => ?_⟩
  have ht := hK.dist_le_mul x (hm hx).1 y (mem_of_mem_nhds hS)
  rw [hy.2,Real.dist_eq,sub_zero] at ht
  exact ht.trans (mul_le_mul (le_add_of_nonneg_right zero_le_one)
    (mem_closedBall.mp hx) dist_nonneg (by positivity))

lemma power_bound {a b t r q : ℝ} (hp : 0 < h) (ha : 0 < a) (hb : 0 < b)
    (hl : a*h^N ≤ r) (hu : q ≤ b*h^(N+1)) (he : t*r^2 ≤ q^3) :
    t ≤ b^3/a^2 * h^(N+3) := by
  have hr : 0 < r := lt_of_lt_of_le (by positivity) hl
  apply le_of_mul_le_mul_right _ (pow_pos hr 2)
  calc
    _ ≤ (b*h^(N+1))^3 := he.trans (Odd.strictMono_pow (by decide : Odd 3) |>.monotone hu)
    _ = b^3/a^2 * h^(N+3) * (a*h^N)^2 := by rw [pow_add,pow_succ]; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl _) (by positivity)

lemma energy_bound (hd : Geometry d) (hN : N ≤ 5) (hc : 0 < C) :
    ∃ D > (0:ℝ), ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ {c U}, Upper d h c C U →
      ∃ v : Field N, ClassicalField d v ∧ (∀ x ∈ d.closed, 0 ≤ v x) ∧
        Solves d h (U-v) ∧ Count d h (U-v) (Iio 0) 1 ∧ cube d v ≤ D*h^(N+3) := by
  obtain ⟨y,R,hR,hy⟩ := interface_point hd
  obtain ⟨K,hK,hg⟩ := test_uniform N
  have ho := omega_pos N
  let a : ℝ := (1/2:ℝ)^N * omega N
  let b : ℝ := (K^2+2*C*(1+R))*omega N
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  refine ⟨b^3/a^2,by positivity,?_⟩
  filter_upwards [hy] with h hh
  intro c U s
  obtain ⟨v,hv,hp,he,hi,hm⟩ := s.second hd hN
  obtain ⟨w,hw⟩ := Physical.classical hd (f := test h y) (fun _ _ => (test_reg h y).contDiffAt)
  refine ⟨v,hv,hp,he,hi,power_bound s.pos ha hb ?_ (test_form s hK (hg h s.pos y) hR hh.2 hw) (hm w)⟩
  rw [objective_eq hw]
  apply le_trans _ (test_cube hd s.pos hh.1)
  unfold a
  rw [div_pow,div_pow,one_pow]
  exact le_of_eq (by ring)

end Corner.Outside
