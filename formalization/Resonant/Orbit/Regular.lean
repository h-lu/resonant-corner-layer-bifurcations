module
public import Resonant.Orbit.Weight

@[expose] public noncomputable section
namespace Corner.Orbit
open Set Filter Topology MeasureTheory
open scoped ContDiff Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {f g w u : Wave} {U V W : WaveJet} {M : Cylinder} {v : Normal}
  {a b c h z x t ε : ℝ} {s : ℂ} {i j k m n : ℕ} {p q : ℝ × ℝ}
open Meridian
variable {S : Scale} {y y₁ : H} {v₀ v₁ : graph S.A}
variable {r r₀ r₁ : Param}
open scoped BoundedContinuousFunction ENNReal
variable {F G : Plane → ℝ}


def bundle (f : Wave) (r : Param) (p : Plane) := fac p.1 r * trav f p r

lemma bundle_uniform (hf : rapidWave f) : Uniform (bundle f) := by
  constructor
  · have h₁ : ContDiff ℝ ∞ (fun t : Param × Plane => ((1+t.2.1^2:ℝ):ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_const.add ((contDiff_fst.comp contDiff_snd).pow 2))
    exact (h₁.mul (phase_smooth.comp (by fun_prop :
      ContDiff ℝ ∞ (fun t : Param × Plane => t.2.1*t.1.2)))).mul
      (hf.1.comp ((contDiff_fst.comp contDiff_fst).add contDiff_snd))
  intro n u
  let R := |u.1.1|+1
  have hr : 0 ≤ R := by unfold R; positivity
  choose C hc hC using trav_bound hf hr
  let B (i : ℕ) := (n.choose i:ℝ) * ‖ContinuousLinearMap.snd ℝ Plane ℝ‖^i * C (n-i) (i+2)
  refine ⟨∑ i ∈ Finset.range (n+1), B i,
    Finset.sum_nonneg (fun i _ => mul_nonneg (by positivity) (hc _ _)),?_⟩
  have ha : Continuous (fun r : Param => |r.1.1|) := by fun_prop
  filter_upwards [ha.continuousAt.eventually (gt_mem_nhds
    (show |u.1.1| < R by unfold R; linarith))] with r h
  intro p
  refine (norm_iteratedFDeriv_mul_le (fac_smooth p.1) (trav_smooth hf p) r (n := n)
    (by simp)).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (fac_bound p.1 i r)
    (Nat.cast_nonneg (α := ℝ) (n.choose i))) (norm_nonneg _)).trans ?_
  rw [← mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC _ _ r (le_of_lt h) p) (by positivity)

def envelope : Wave := fun z _ => (((1+z^2)⁻¹ : ℝ) : ℂ)

lemma envelope_mem : WaveL2 envelope := by
  have hc : Continuous (Function.uncurry envelope) := by
    unfold envelope Function.uncurry
    exact Complex.continuous_ofReal.comp (Continuous.inv₀ (by fun_prop) (fun _ => by positivity))
  have hv : Integrable (fun p : Plane => (1+p.1^2)⁻¹) meridianMeasure := by
    simpa [meridianMeasure,circleMeasure] using
      integrable_inv_one_add_sq.mul_prod (integrable_const (μ := circleMeasure) (1:ℝ))
  refine (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr ?_
  refine hv.mono' (hc.norm.pow 2).aestronglyMeasurable ?_
  filter_upwards with p
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  change ‖(((1+p.1^2)⁻¹:ℝ):ℂ)‖^2 ≤ _
  rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  exact pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by nlinarith)) (by decide)

lemma bundle_action (hf : rapidWave f) (r : Param) :
    action r (rep f) = actL ((bundle_uniform hf).bcf r) (rep envelope) := by
  refine (action_rep hf r).eq (Rep.congr (actL_rep _ (read envelope_mem)) ?_)
  filter_upwards with p
  simp only [Function.uncurry,Uniform.eval,bundle,fac,trav,envelope,move_apply,
    Prod.fst_add,Prod.snd_add,Complex.ofReal_inv]
  rw [add_comm r.1.1,add_comm r.1.2,mul_comm p.1 r.2]
  have hn : ((1+p.1^2:ℝ):ℂ) ≠ 0 := by exact_mod_cast (by positivity : 1+p.1^2 ≠ 0)
  field_simp

def Smooth (y : H) := ContDiffAt ℝ ∞ (fun r => action r y) 0

lemma smooth_action (hf : rapidWave f) : ContDiff ℝ ∞ (fun r => action r (rep f)) := by
  rw [funext (bundle_action hf)]
  exact (((ContinuousLinearMap.apply ℂ H (rep envelope)).comp actL).restrictScalars ℝ).contDiff.comp
    (bundle_uniform hf).contDiff


end Corner.Orbit
