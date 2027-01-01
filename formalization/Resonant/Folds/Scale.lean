module
public import Resonant.Folds.Tangent

@[expose] public noncomputable section
namespace Corner.Folds
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti Physical Nonlinear
open scoped ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {N : ℕ}
variable {B : Base N} {x y : E N} {f g : Field N} {u v w : X B} {h a : ℝ}
variable {φ : Field N} {μ : ℝ} {z : X B}
variable {K U : Set (E N)}
variable {p p' : Y B} {r : X B} {b : ℝ}

namespace Arc
variable (c : Arc z a u v)


def param (t : ℝ) := c.lam t ^ ((↑(3:ℕ):ℝ)⁻¹)

lemma cube_param : (fun t => c.param t ^ 3) =ᶠ[𝓝 0] c.lam :=
  c.lam_pos.mono fun _ h => Real.rpow_inv_natCast_pow h.le (by decide)

lemma param_pos : ∀ᶠ t in 𝓝 0, 0 < c.param t :=
  c.lam_pos.mono fun _ h => Real.rpow_pos_of_pos h _

lemma param_smooth : ∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ c.param t :=
  c.local_eq.mono fun _ h => h.2.1.rpow_const_of_ne h.1.ne'

lemma param_deriv (hp : reg z (a,u,v)) : deriv c.param 0 = 0 := by
  have h := (c.deriv_lam hp).rpow_const (p := (↑(3:ℕ):ℝ)⁻¹)
    (Or.inl c.lam_pos.self_of_nhds.ne')
  unfold param
  simpa using h.deriv

lemma param0 (d : Arc z (h^3) u v) (hh : 0 < h) : d.param 0 = h := by
  rw [param,d.lam0,Real.pow_rpow_inv_natCast hh.le (by decide)]

lemma curvature_physical (hp : reg z (a,u,v))
    (hf : ClassicalField B.d f) (hu : ∀ x : B.d.closed, f x = u x)
    (hφ : ∀ x : B.d.closed, φ x = v x) :
    iteratedDeriv 2 (fun t => c.param t ^ 3) 0 = -2*cube B.d φ / Pairing B.d φ (-Lap f) := by
  rw [c.cube_param.iteratedDeriv_eq 2]
  have he := speed_physical hp.1 hf hu hφ
  have hn : Pairing B.d φ (-Lap f) ≠ 0 := fun h => hp.speed_ne (he.trans (mul_eq_zero_of_right _ h))
  have h := c.curvature hp
  rw [he,pair_cube hφ] at h
  apply (eq_div_iff hn).mpr
  apply mul_left_cancel₀ (show 0 < a from hp.1.pos).ne'
  linarith only [h]

lemma local_chart (hp : reg z (a,u,v)) :
    ∀ᶠ q : State B in 𝓝 (a,u), eqn q.1 q.2 z = 0 →
      c.lam (pair B v (q.2-u)) = q.1 ∧ c.state (pair B v (q.2-u)) = q.2 := by
  obtain ⟨G,hG⟩ := hp.chart_left
  have ht : Tendsto (fun t => (c.lam t,c.state t)) (𝓝 0) (𝓝 (a,u)) :=
    c.tend_lam.prodMk_nhds c.tend_state
  have hn : Tendsto (fun q : State B => pair B v (q.2-u)) (𝓝 (a,u)) (𝓝 0) := by
    have h : Continuous (fun q : State B => pair B v (q.2-u)) := by fun_prop
    simpa using (h.tendsto (a,u))
  filter_upwards [hG,hn.eventually (ht.eventually hG),hn.eventually c.proj,hn.eventually c.sol]
    with q hq hq' hproj heq hz
  rw [chart,hz] at hq
  rw [chart,hproj,heq,hq] at hq'
  exact ⟨(congrArg Prod.fst hq').symm,(congrArg Prod.snd hq').symm⟩

lemma pullback (d : Arc z (h^3) u v) (hp : reg z (h^3,u,v)) {r : ℝ} (hr : 0 < r) :
    ∃ ε > 0, ∀ (b : ℝ) (w : X B), |b-h| < ε → dist w u < ε → eqn (b^3) w z = 0 →
      |pair B v (w-u)| < r ∧ d.lam (pair B v (w-u)) = b^3 ∧ d.state (pair B v (w-u)) = w := by
  have he : ∀ᶠ q : State B in 𝓝 (h,u), eqn (q.1^3) q.2 z = 0 →
      |pair B v (q.2-u)| < r ∧ d.lam (pair B v (q.2-u)) = q.1^3 ∧ d.state (pair B v (q.2-u)) = q.2 := by
    have hc : Continuous (fun q : State B => (q.1^3,q.2)) := by fun_prop
    have hk : Continuous (fun q : State B => |pair B v (q.2-u)|) := by fun_prop
    filter_upwards [(hc.tendsto (h,u)).eventually (d.local_chart hp),
      (hk.tendsto (h,u)).eventually (gt_mem_nhds (by simpa using hr))] with q hx hy hz
    exact ⟨hy,hx hz⟩
  obtain ⟨ε,hε,hs⟩ := Metric.eventually_nhds_iff.mp he
  exact ⟨ε,hε,fun b w hb hw => hs (y := (b,w))
    (by rw [Prod.dist_eq,Real.dist_eq]; exact max_lt hb hw)⟩

end Arc

end Corner.Folds

