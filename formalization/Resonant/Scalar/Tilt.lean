module
public import Resonant.Scalar.Unforced
public import Resonant.Scalar.Extension

@[expose] public noncomputable section
namespace Corner.ScalarModel
open Set Filter Topology Metric
open scoped Classical NNReal ENNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 300000
open Corner.Germ Quadratic
variable {A : Type} [NormedCommRing A] [NormedAlgebra ℝ A] [CompleteSpace A]


/-- Vary the scalar slope while keeping the forcing zero. -/
def tilt (z : Core A × ℝ) : Param A := ((z.1,0),z.2)

omit [CompleteSpace A] in
lemma tilt_reg : ContDiff ℝ ω (tilt (A := A)) :=
  (contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd

lemma tilt_eq (u : Core A) (a t : ℝ) :
    f (tilt (u,a),t) = a*t + f (pure u,t) := by
  change (0:ℝ) + a*t + t^2 + test (pure u) (change (pure u,t)) =
    a*t + (0 + 0*t + t^2 + test (pure u) (change (pure u,t)))
  ring

lemma axis_line (a t : ℝ) : f (tilt ((0:Core A),a),t) = a*t + t^2 := by
  simp [f,tilt,shift,test]

lemma tilt_minimum : ∀ᶠ a in 𝓝 (0:ℝ), (form A).value (tilt (0,a)) = -(a^2)/4 := by
  have ht : Tendsto (fun a : ℝ => (tilt ((0:Core A),a),-a/2)) (𝓝 0) (𝓝 0) := by
    have hi : Tendsto (fun a : ℝ => ((0:Core A),a)) (𝓝 0) (𝓝 0) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    have hh : Tendsto (fun a : ℝ => -a/2) (𝓝 0) (𝓝 0) := by
      simpa using (show Continuous (fun a : ℝ => -a/2) by fun_prop).tendsto 0
    exact ((tilt_reg.continuous.tendsto 0).comp hi).prodMk_nhds hh
  filter_upwards [ht.eventually (form A).crit.unique] with a ha
  have he : dx f (tilt ((0:Core A),a),-a/2) = 0 := by
    simp only [dx,axis_line]
    have hd := hasDerivAt_id' (-a/2)
    refine ((hd.const_mul a).add (hd.pow 2)).deriv.trans ?_
    norm_num
    ring
  have hc : (form A).c (tilt (0,a)) = -a/2 := ha he
  rw [Morse.value,minimum,hc,axis_line]
  ring

def offset (z : Core A × ℝ) := (form A).Y (tilt z,0)

lemma offset_reg : ContDiffAt ℝ ω (offset (A := A)) 0 :=
  (form A).analytic.comp (f := fun z => (tilt z,0)) 0 (tilt_reg.contDiffAt.prodMk contDiffAt_const)

lemma tilt_square : ∀ᶠ z in 𝓝 (0:Core A × ℝ),
    (form A).value (tilt z) = -((offset z)^2) := by
  have ht : Tendsto (fun z : Core A × ℝ => (tilt z,(0:ℝ))) (𝓝 0) (𝓝 0) :=
    (tilt_reg.continuous.tendsto 0).prodMk_nhds tendsto_const_nhds
  filter_upwards [ht.eventually (form A).square,(continuous_fst.tendsto _).eventually pure_jets]
    with z he hz
  have hf : f (tilt z,0) = 0 := by rw [tilt_eq z.1 z.2,hz.1]; ring
  exact eq_neg_of_add_eq_zero_left (he.symm.trans hf)

lemma offset_zero : ∀ᶠ u in 𝓝 (0:Core A), offset (u,0) = 0 := by
  have ht : Tendsto (fun u : Core A => (u,(0:ℝ))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [ht.eventually tilt_square,pure_zero] with u he hz
  exact sq_eq_zero_iff.mp (neg_eq_zero.mp (he.symm.trans hz.2))

lemma tilt_factor : ∃ q : Core A × ℝ → ℝ, ContDiffAt ℝ ω q 0 ∧ q 0 = -(1/4) ∧
    ∀ᶠ z in 𝓝 (0:Core A × ℝ), (form A).value (tilt z) = z.2^2*q z := by
  obtain ⟨r,hr,he⟩ := divide (offset_reg (A := A)).analyticAt
  let q := fun z => -((r z)^2)
  have hq : ContDiffAt ℝ ω q 0 := (hr.contDiffAt.pow 2).neg
  have hf : ∀ᶠ z in 𝓝 (0:Core A × ℝ), (form A).value (tilt z) = z.2^2*q z := by
    filter_upwards [he,tilt_square,(continuous_fst.tendsto _).eventually offset_zero]
      with z h ht hz
    rw [ht,h,hz,zero_add,mul_pow]
    exact (mul_neg ..).symm
  refine ⟨q,hq,?_,hf⟩
  have ht : Tendsto (fun a : ℝ => ((0:Core A),a)) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds
  apply tendsto_nhds_unique_of_eventuallyEq (hq.continuousAt.tendsto.comp ht)
    (tendsto_const_nhds (x := -((1:ℝ)/4)))
  filter_upwards [ht.eventually hf,(tilt_minimum (A := A)).filter_mono nhdsWithin_le_nhds,
    eventually_mem_nhdsWithin] with a ha hm hx
  apply mul_left_cancel₀ (pow_ne_zero 2 (show a ≠ 0 from hx))
  exact ha.symm.trans (hm.trans (by ring))

end Corner.ScalarModel
