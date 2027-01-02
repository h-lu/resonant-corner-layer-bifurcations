module
public import Resonant.Means.Trace

@[expose] public noncomputable section
namespace Corner.Means
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open MeasureTheory TopologicalSpace Physical Outside Nonlinear Folds Reduce Away Locality
open scoped RealInnerProductSpace
variable {N : ℕ} {d e : Data N} {B B' : Base N} {x y z : E N} {D Ω T : Set (E N)} {U V F G : Family N}
  {v : Normal} {p q u w f g φ ψ : Field N} {i j k n M : ℕ} {a b c h r s t L A C θ : ℝ}
  {ι : Type} {R : Regime ι} {S : Set ℝ} {H : ℕ → ℝ} {I : ℕ → ℕ}


open Zoom
variable {χ : Line}

def Within (d : Data N) (D : Set (E N)) (U : Family N) (C : ℝ) (M : ℕ) (h : ℝ) :=
  ∀ u, Solves d h u → SupLE d (u-U h) (h^(1+((M:ℝ)+1))) → Layer d D C M 0 h u

lemma single_order (hd : Geometry d) (hv : Calibrated v) (hD : Label d D)
    (hc : Cut χ d.r₀) (hj : j ≤ M) : ∀ᶠ C : ℝ in atTop, ∀ p, Smooth d.closed p →
    ∀ V, Reference v (d.mean p) D V → Traced v (d.mean p) D V χ →
      ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ u, Solves (d.mean p) h u →
        SupLE d (u-V h) (h^(1+((M:ℝ)+1))) → ∀ y ∈ d.surface, ∀ r : ℝ, |r| < d.r₀ →
          covNorm (d.mean p) (traceError (d.mean p) u r) j y ≤ C*h := by
  obtain ⟨K,hK,hk⟩ := trace_bound hd hv hD hc j
  filter_upwards [eventually_ge_atTop (1+K)] with C hC p hp V hV ht
  have hg := mean_geometry hd hp
  obtain ⟨A,hA,ha⟩ := strip_rate hg hV (by positivity : 0 < (M:ℝ)+1) j
  filter_upwards [hk p hp V hV ht,ha,smoothN hV.1,Ioo_mem_nhdsGT one_pos,
      Ioo_mem_nhdsGT (inv_pos.mpr hA)] with t h₁ h₂ hs h₃ h₄ u hu hc z hz r hr
  have hh : 0 < t := h₃.1
  have h₅ : A*t ≤ 1 := by rw [mul_comm,← le_div_iff₀ hA,one_div]; exact h₄.2.le
  have h₆ := trace_around hg hz hr (interior_smooth hg hu)
  have h₇ := trace_around hg hz hr (f := V t) (fun _ hx => hs.2 _ (subset_closure hx))
  have h₈ := h₂ u hu hc z hz r hr
  rw [restrict_sub] at h₈
  refine (cov_triangle hg hz h₆ h₇ j).trans ((add_le_add h₈ (h₁ z hz r hr)).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hC hh.le)
  rw [add_mul]
  refine add_le_add ?_ le_rfl
  have hj' : (j:ℝ) ≤ M := by exact_mod_cast hj
  refine le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hh h₃.2.le
    (by linarith only [hj'] : (2:ℝ) ≤ 1+((M:ℝ)+1)-j)) hA.le) ?_
  rw [Real.rpow_two,sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right h₅ hh.le

theorem common_class (hd : Geometry d) (hv : Calibrated v) (hD : Label d D)
    (hc : Cut χ d.r₀) (hM : 2 ≤ M) : ∀ᶠ C : ℝ in atTop, ∀ p, Smooth d.closed p →
    ∀ V, Reference v (d.mean p) D V → Traced v (d.mean p) D V χ →
      ∀ᶠ h in 𝓝[>] (0:ℝ), Within (d.mean p) D V C M h := by
  have hi := eventually_all.mpr fun j : Fin (M+1) =>
    single_order hd hv hD hc (Nat.le_of_lt_succ j.isLt)
  filter_upwards [hi,eventually_gt_atTop (0:ℝ)] with C hC hc p hp V hV ht
  have hg := mean_geometry hd hp
  have hr : 0 < (M:ℝ)+1 := by positivity
  filter_upwards [eventually_all.mpr fun j => hC j p hp V hV ht,outer_bound hg hV hr,
    close_sign hg hv hD hV hr] with h hh ho hs u hu hU
  refine ⟨hD,⟨hu,hc,⟨hM,le_rfl,one_pos⟩,?_,ho u hU⟩,hs u hU⟩
  intro y hy r hr j hj
  rw [zero_mul,sub_zero,Real.rpow_one]
  exact hh ⟨j,Nat.lt_succ_of_le hj⟩ u hu hU y hy r hr

end Corner.Means
