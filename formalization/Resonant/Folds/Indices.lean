module
public import Resonant.Folds.Nearby
public import Resonant.Folds.Uniqueness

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

lemma pot_limit (c : Arc z (h^3) u v) (hh : 0 < h) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 0, dist (pot (h^3) u) (pot (c.param t ^ 3) (c.state t)) < ε := by
  have hc := pot_cont ((pow_pos hh 3).ne') u
  have ht := hc.tendsto.comp (c.tend_lam.prodMk_nhds c.tend_state)
  filter_upwards [c.cube_param,(Metric.tendsto_nhds.mp ht ε hε)] with t he hd
  rw [dist_comm,he]
  exact hd

lemma val_limit (c : Arc z (h^3) u v) (hh : 0 < h) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 0, |c.value t / c.param t / c.param t ^ 2| < ε := by
  have h := (c.tend_value.div c.tend_lam (pow_pos hh _).ne').abs
  rw [zero_div,abs_zero] at h
  filter_upwards [c.cube_param,h.eventually (gt_mem_nhds hε)] with t he ht
  rw [div_div,show c.param t * c.param t ^ 2 = c.lam t by rw [← he]; ring]
  exact ht

lemma level (c : Arc z (h^3) u v) (g : Field N) :
    ∀ᶠ t in 𝓝 0, ∀ F, ClassicalField B.d F → (∀ x : B.d.closed, F x = c.state t x) →
      Level (B.d.perturb g) (c.param t) F (c.value t / c.param t) := by
  filter_upwards [c.param_pos,c.cube_param,c.norm_eq,c.eig] with t ht he hn hk F hF h
  rw [← he] at hk
  obtain ⟨φ,hφ,_⟩ := mode_of_eigen ht hF h hk hn g
  exact ⟨φ,hφ⟩

lemma indices (c : Arc z (h^3) u v) (hp : reg z (h^3,u,v)) (hh : 0 < h)
    (hf : ClassicalField B.d f) (hu : ∀ x : B.d.closed, f x = u x) (g : Field N) :
    ∃ n : ℕ, ∀ᶠ t in 𝓝 0, ∀ F, ClassicalField B.d F → (∀ x : B.d.closed, F x = c.state t x) →
      Nearest (B.d.perturb g) (c.param t) F (c.value t / c.param t) ∧
      Inertia (B.d.perturb g) (c.param t) F (n + if c.value t < 0 then 1 else 0)
        (if t = 0 then 1 else 0) := by
  obtain ⟨A⟩ := expansion (plain_setup B hh hf)
  obtain ⟨i,hi,ε,hε,hgap⟩ := old_gap A (hp.physical_simple hh hf hu g)
  refine ⟨(A.val ⁻¹' Iio 0).ncard,?_⟩
  filter_upwards [c.param_pos,c.pot_limit hh hε,c.val_limit hh hε,c.level g,c.eigen_zero hp]
    with t ht hd hv hl hz F hF h
  obtain ⟨M⟩ := expansion (plain_setup B ht hF)
  have hn := neighbours (M := M) hu h hgap hd hv
  obtain ⟨he,hnear⟩ := nearest_of_gap (M := M) (hl F hF h) (fun j hj => (hn j hj).2)
  have hct := inertia_of_gap hi he hn g
  have hneg : c.value t / c.param t < 0 ↔ c.value t < 0 := by rw [div_lt_iff₀ ht,zero_mul]
  have hzero : c.value t / c.param t = 0 ↔ t = 0 := by simp [ht.ne',hz]
  rw [if_congr hneg rfl rfl,if_congr hzero rfl rfl] at hct
  exact ⟨hnear,hct⟩

end Arc


end Corner.Folds

