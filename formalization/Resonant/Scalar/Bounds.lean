module
public import Resonant.Scalar.Unforced
public import Resonant.Germ.Window
public import Resonant.Isolate.Gain

@[expose] public noncomputable section
namespace Corner.ScalarModel
open Set Filter Topology Metric
open scoped Classical NNReal ENNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 300000
open Corner.Germ Quadratic
variable {A : Type} [NormedCommRing A] [NormedAlgebra ℝ A] [CompleteSpace A]


open Away Isolate RankOne
variable {ι : Type} {R : Regime ι} {d M b : ι → ℝ} {T : ι → A →L[ℝ] A}
    {v e : ι → A} {l : ι → A →L[ℝ] ℝ} {K : ℝ}

structure Bounds (R : Regime ι) (M b : ι → ℝ) (T : ι → A →L[ℝ] A) (v e : ι → A)
    (l : ι → A →L[ℝ] ℝ) : Prop where
  positive : ∀ᶠ i in R.l, 0 < M i
  mass : Cost R false M
  lower : Cost R false (fun i => (M i)⁻¹)
  slope : Cost R true b
  operator : Cost R false T
  vec : Cost R false v
  residual : Cost R true e
  test : Cost R false l

def Shrinks (R : Regime ι) (d M : ι → ℝ) (T : ι → A →L[ℝ] A) (v : ι → A)
    (l : ι → A →L[ℝ] ℝ) :=
  Tendsto (fun i => base (d i) (M i) (T i) (v i) (l i)) R.l (𝓝 0)

namespace Bounds
variable (h : Bounds R M b T v e l)
include h

omit [CompleteSpace A] in
lemma shrinks :
    ∀ᶠ K : ℝ in atTop, Shrinks R (fun i => R.h i^K) M T v l := by
  filter_upwards [eventually_gt_atTop (0:ℝ),decay_of_cost h.mass,
    decay_of_cost (Y := A →L[ℝ] A) h.operator,decay_of_cost h.vec,
    decay_of_cost (Y := A →L[ℝ] ℝ) (h.test.smul h.lower)] with K hK hm ht hv hl
  have ha : Tendsto (fun i => (R.h i^K/M i) • l i) R.l (𝓝 0) := by
    simpa only [div_eq_mul_inv,smul_smul] using hl
  exact ((R.rpow hK).prodMk_nhds hm).prodMk_nhds ((ht.prodMk_nhds hv).prodMk_nhds ha)

omit [CompleteSpace A] in
lemma noise (hi : Cost R false (fun i => (d i)⁻¹)) :
    Cost R true (fun i => forcing (d i) (M i) (T i) (e i) (l i)) := by
  have hn : Cost R false (fun i => -(d i ^ 7)⁻¹) :=
    Cost.of_le (poly_inv_pow hi 7) (Eventually.of_forall fun _ => (norm_neg _).le)
  exact ((apply_right h.operator h.residual).smul hn).prod
    (cost_div (apply_right h.test h.residual) (poly_inv_mul h.lower (poly_inv_pow hi 10)))

omit [CompleteSpace A] in
lemma deviation (hi : Cost R false (fun i => (d i)⁻¹)) :
    Cost R true (fun i => scaled (d i) (M i) (b i) (T i) (v i) (e i) (l i) -
      pure (base (d i) (M i) (T i) (v i) (l i))) := by
  have hb := cost_div h.slope (poly_inv_mul h.lower (poly_inv_pow hi 5))
  refine (((Cost.zero (Y := Core A) R true).prod (h.noise hi)).prod hb).congr ?_
  exact Eventually.of_forall fun i => Prod.ext (Prod.ext (sub_self _) (sub_zero _)) (sub_zero _)

omit [CompleteSpace A] in
lemma origin (hi : Cost R false (fun i => (d i)⁻¹)) (hs : Shrinks R d M T v l) :
    Tendsto (fun i => scaled (d i) (M i) (b i) (T i) (v i) (e i) (l i)) R.l (𝓝 0) := by
  have hh : Tendsto (pure (A := A)) (𝓝 0) (𝓝 0) := pure_reg.continuous.tendsto 0
  simpa only [Function.comp_def,sub_add_cancel,zero_add] using
    (flat_zero (h.deviation hi)).add (hh.comp hs)
lemma rates (hp : ∀ᶠ i in R.l, 0 < d i) (hd : Cost R false d)
    (hi : Cost R false (fun i => (d i)⁻¹)) (hs : Shrinks R d M T v l) :
    Morse.Rates R (form A) (fun i => scaled (d i) (M i) (b i) (T i) (v i) (e i) (l i))
      (fun i => d i^5) (fun i => M i*d i^5) := by
  have hz := h.origin hi hs
  have hh : Tendsto (pure (A := A)) (𝓝 0) (𝓝 0) := pure_reg.continuous.tendsto 0
  have hb := hh.comp hs
  have hzero := hs.eventually pure_zero
  have ha := hp.mono fun _ h => pow_pos h 5
  refine ⟨hz,?_,?_,ha,(h.positive.and ha).mono (fun _ hi => mul_pos hi.1 hi.2),
    poly_pow hd 5,h.mass.mul (poly_pow hd 5),poly_inv_pow hi 5,
    poly_inv_mul h.lower (poly_inv_pow hi 5)⟩
  · exact flat_zero_section ((form A).reg f_reg) hz hb (h.deviation hi)
      (hzero.mono fun _ h => h.2)
  exact flat_zero_section (form A).crit.reg hz hb (h.deviation hi) (hzero.mono fun _ h => h.1)
end Bounds

end Corner.ScalarModel
