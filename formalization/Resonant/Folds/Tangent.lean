module
public import Resonant.Folds.Path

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


lemma linear : ∀ᶠ t in 𝓝 0,
    L (c.lam t) (c.state t) (deriv c.state t) + deriv c.lam t • D (c.state t) = 0 := by
  filter_upwards [c.local_eq,c.sol.eventually_nhds] with t ht hs
  have hl := (ht.2.1.differentiableAt (by simp)).hasDerivAt
  have hw := (ht.2.2.1.differentiableAt (by simp)).hasDerivAt
  have h := deriv_eqn hl hw (hasDerivAt_const t z)
  have he : HasDerivAt (fun _ => (0:X B)) _ t := h.congr_of_eventuallyEq
    (show (fun _ => (0:X B)) =ᶠ[𝓝 t] (fun r => eqn (c.lam r) (c.state r) z) from
      hs.mono fun _ h => h.symm)
  simpa using he.unique (hasDerivAt_const t (0:X B))

lemma state_proj : pair B v (deriv c.state 0) = 1 := by
  have hd := (c.state_smooth.differentiableAt (by simp)).hasDerivAt
  have h := (pair B v).hasFDerivAt.comp_hasDerivAt _ (hd.sub_const u)
  exact h.unique ((hasDerivAt_id' _).congr_of_eventuallyEq c.proj)

lemma tangent (hp : reg z (a,u,v)) : deriv c.lam 0 = 0 ∧ deriv c.state 0 = v := by
  have h := c.linear.self_of_nhds
  rw [lam0,state0] at h
  obtain ⟨h₁,h₂⟩ := hp.tangent h
  exact ⟨h₁,by rw [h₂,c.state_proj,one_smul]⟩

lemma deriv_lam (hp : reg z (a,u,v)) : HasDerivAt c.lam 0 0 :=
  by simpa only [(c.tangent hp).1] using (c.lam_smooth.differentiableAt (by simp)).hasDerivAt

lemma deriv_state (hp : reg z (a,u,v)) : HasDerivAt c.state v 0 := by
  simpa only [(c.tangent hp).2] using (c.state_smooth.differentiableAt (by simp)).hasDerivAt

lemma eigen_speed (hp : reg z (a,u,v)) : deriv c.value 0 = 2 * pair B v (v*v) := by
  have hm := (c.mode_smooth.differentiableAt (by simp)).hasDerivAt
  have hd := (c.value_smooth.differentiableAt (by simp)).hasDerivAt
  have h1 := deriv_L (c.deriv_lam hp) (c.deriv_state hp) hm
  have h2 := hd.smul ((S B).hasFDerivAt.comp_hasDerivAt _ hm)
  have h := h1.unique (h2.congr_of_eventuallyEq c.eig)
  simp only [lam0,state0,mode0,value0,zero_smul,add_zero,zero_add,Function.comp_apply] at h
  have hh := congrArg (covector a u v) h
  rw [map_add,covector_L hp.1.ker,map_smul,smul_eq_mul,covector_S hp.1.ker,map_smul,
    smul_eq_mul,covector_norm hp.1] at hh
  apply mul_right_cancel₀ (show 0 < a from hp.1.pos).ne'
  linarith only [hh]

lemma eigen_zero (hp : reg z (a,u,v)) : ∀ᶠ t in 𝓝 0, c.value t = 0 ↔ t = 0 := by
  have h := (c.value_smooth.differentiableAt (by simp)).hasDerivAt
  have hn : deriv c.value 0 ≠ 0 := by rw [c.eigen_speed hp]; exact mul_ne_zero two_ne_zero hp.cube_ne
  have he := h.eventually_ne (c := 0) hn
  rw [eventually_nhdsWithin_iff] at he
  filter_upwards [he] with t ht
  exact ⟨fun hc => by_contra fun h => ht h hc,fun h => h.symm ▸ c.value0⟩

lemma curvature (hp : reg z (a,u,v)) :
    iteratedDeriv 2 c.lam 0 * speed a u v = -2 * a * pair B v (v*v) := by
  have hL := (c.lam_smooth.derivWithin
    (by simp : (1:ℕ∞ω)+1 ≤ ∞)).differentiableAt (by simp) |>.hasDerivAt
  have hS := (c.state_smooth.derivWithin
    (by simp : (1:ℕ∞ω)+1 ≤ ∞)).differentiableAt (by simp) |>.hasDerivAt
  have h1 := deriv_L (c.deriv_lam hp) (c.deriv_state hp) hS
  have h2 := hL.smul (deriv_D (c.deriv_state hp))
  have h := (h1.add h2).unique ((hasDerivAt_const (0:ℝ) (0:X B)).congr_of_eventuallyEq c.linear)
  simp only [lam0,state0,(c.tangent hp).2,(c.tangent hp).1,zero_smul,add_zero,zero_add] at h
  have hh := congrArg (covector a u v) h
  rw [map_add,map_add,covector_L hp.1.ker,map_smul,smul_eq_mul,covector_S hp.1.ker,
    map_smul,smul_eq_mul,← speed,map_zero] at hh
  rw [iteratedDeriv_succ,iteratedDeriv_one]
  linarith only [hh]

end Arc

end Corner.Folds

