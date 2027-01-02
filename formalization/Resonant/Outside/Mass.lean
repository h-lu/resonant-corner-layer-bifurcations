module
public import Resonant.Outside.ClassBounds
public import TauCeti.Analysis.InnerProductSpace.Laplacian.MeanValueInequality

/-! A dip of size c h / 2 in the positive correction costs at least
a fixed multiple of h^(N+3) on a single ball. -/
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
variable {D B θ r : ℝ} {M : ℕ}

lemma choose_radius (hc : 0 < c) (B : ℝ) :
    ∃ R > (0:ℝ), R ≤ 1 ∧ B^2*R^2 ≤ c/4 := by
  have ht : ContinuousAt (fun r : ℝ => B^2*r^2) 0 := by fun_prop
  have he := ht.eventually (gt_mem_nhds (show B^2*(0:ℝ)^2 < c/4 by simpa using
    (by positivity : (0:ℝ) < c/4)))
  have hi : ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioo 0 1 := Ioo_mem_nhdsGT one_pos
  obtain ⟨R,hR,h⟩ := (hi.and (he.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨R,hR.1,hR.2.le,le_of_lt h⟩

lemma scaled_error (hh : 0 < h) (he : B^2*R^2 ≤ c/4) (N : ℕ) :
    (B^2/h) * (R*h)^2 / (2*((N:ℝ)+2)) ≤ c/4*h := by
  rw [show (B^2/h)*(R*h)^2 = B^2*R^2*h by field_simp]
  exact (div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) N])).trans
    (mul_le_mul_of_nonneg_right he hh.le)

lemma Pair.local_average (s : Pair d h c C D U v) (hm : Member d B M θ h (U-v))
    (he : B^2*R^2 ≤ c/4) (hi : closedBall y (R*h) ⊆ d.Ω) (hp : c/2*h ≤ v y) :
    volume.real (ball y (R*h))*(c/4*h) ≤ ∫ x in ball y (R*h), v x := by
  have hs := ball_subset_closedBall.trans hi
  have hmv := TauCeti.mul_le_setIntegral_ball_add_of_neg_le_laplacian (μ := volume)
    (w := v) (x₀ := y) (R := R*h) (K := B^2/h)
    (fun _ hx => (s.reg.1 _ (subset_closure (hs hx))).contDiffWithinAt)
    ((classical_cont s.reg).mono (hi.trans subset_closure))
    (fun _ hx => s.lap_lower hm (hs hx))
  have hv : 0 ≤ volume.real (ball y (R*h)) := measureReal_nonneg
  linarith only [hmv,mul_le_mul_of_nonneg_right
    (scaled_error s.upper.pos he (Module.finrank ℝ (E N))) hv,
    mul_le_mul_of_nonneg_left hp hv]

lemma average_cube (S : Set (E N)) (hS : MeasurableSet S) (hs : volume S ≠ ⊤)
    {a : ℝ} (ha : 0 ≤ a) (hp : ∀ x ∈ S, 0 ≤ v x) (hi : IntegrableOn v S)
    (hc : IntegrableOn (fun x => v x^3) S)
    (hm : volume.real S*a ≤ ∫ x in S, v x) :
    volume.real S*a^3 ≤ ∫ x in S, v x^3 := by
  have h₀ : IntegrableOn (fun _ : E N => 2*a^3) S := integrableOn_const hs
  have h : (∫ x in S, (3*a^2)*v x) ≤ ∫ x in S, v x^3 + 2*a^3 := by
    apply integral_mono_ae (hi.integrable.const_mul _) (hc.integrable.add h₀)
    filter_upwards [ae_restrict_mem hS] with x hx
    change (3*a^2)*v x ≤ v x^3 + 2*a^3
    linarith only [mul_nonneg (sq_nonneg (v x-a)) (add_nonneg (hp x hx) (mul_nonneg two_pos.le ha))]
  rw [integral_const_mul,integral_add hc h₀,setIntegral_const,smul_eq_mul] at h
  linarith only [h,mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 3*a^2)]

lemma Pair.local_mass (s : Pair d h c C D U v) (hm : Member d B M θ h (U-v))
    (hR : 0 < R) (he : B^2*R^2 ≤ c/4) (hi : closedBall y (R*h) ⊆ d.Ω)
    (hp : c/2*h ≤ v y) :
    (R^N*omega N*(c/4)^3)*h^(N+3) ≤ ∫ x in ball y (R*h), v x^3 := by
  have hc := s.upper.cp
  have hh := s.upper.pos
  have hv := (classical_cont s.reg).mono (hi.trans subset_closure)
  have hb := isCompact_closedBall y (R*h)
  have ha := average_cube (ball y (R*h)) measurableSet_ball measure_ball_lt_top.ne
    (by positivity : 0 ≤ c/4*h)
    (fun _ hx => s.nonneg _ (subset_closure (hi (ball_subset_closedBall hx))))
    ((hv.integrableOn_compact hb).mono_set ball_subset_closedBall)
    (((hv.pow 3).integrableOn_compact hb).mono_set ball_subset_closedBall)
    (s.local_average hm he hi hp)
  rw [ball_volume _ (mul_pos hR hh)] at ha
  refine le_trans (le_of_eq ?_) ha
  rw [pow_add,mul_pow R]
  ring

end Corner.Outside
