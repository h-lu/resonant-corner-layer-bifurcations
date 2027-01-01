module
public import Resonant.Orbit.Potential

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


def fac (z : ℝ) (r : Param) := ((1+z^2 : ℝ) : ℂ) * phase (z*r.2)
def trav (f : Wave) (p : Plane) (r : Param) := Function.uncurry f (r.1+p)

lemma fac_smooth (z : ℝ) : ContDiff ℝ ∞ (fac z) :=
  contDiff_const.mul (phase_smooth.comp (contDiff_const.mul contDiff_snd))

lemma trav_smooth (hf : rapidWave f) (p : Plane) : ContDiff ℝ ∞ (trav f p) :=
  hf.1.comp (contDiff_fst.add contDiff_const)

lemma fac_bound (z : ℝ) (i : ℕ) (r : Param) :
    ‖iteratedFDeriv ℝ i (fac z) r‖ ≤
      ‖ContinuousLinearMap.snd ℝ Plane ℝ‖^i * (1+|z|)^(i+2) := by
  let L := ContinuousLinearMap.snd ℝ Plane ℝ
  have hd : ContDiff ℝ ∞ (fun t => phase (z*t)) :=
    phase_smooth.comp (contDiff_const.mul contDiff_id)
  change ‖iteratedFDeriv ℝ i (((1+z^2:ℝ):ℂ) • ((fun t => phase (z*t)) ∘ L)) r‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply ((hd.comp L.contDiff).contDiffAt.of_le (by simp)),
    norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    L.iteratedFDeriv_comp_right hd _ (by simp)]
  refine (mul_le_mul_of_nonneg_left (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _)
    (by positivity)).trans ?_
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv,phase_it,norm_mul,norm_pow,Complex.norm_I,
    Complex.norm_real,Real.norm_eq_abs,phase_norm,one_mul,mul_one]
  rw [mul_comm _ (‖L‖ ^ i),mul_left_comm,pow_add,mul_comm (1+z^2)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul
    (pow_le_pow_left₀ (abs_nonneg z) (by linarith) i)
    (by nlinarith [sq_abs z,abs_nonneg z]) (by positivity) (by positivity)) (by positivity)

lemma trav_bound (hf : rapidWave f) {R : ℝ} (hR : 0 ≤ R) (i j : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ r : Param, |r.1.1| ≤ R → ∀ p : Plane,
    (1+|p.1|)^j * ‖iteratedFDeriv ℝ i (trav f p) r‖ ≤ C := by
  let L := ContinuousLinearMap.fst ℝ Plane ℝ
  obtain ⟨C,hC,hb⟩ := hf.2.2 i j
  refine ⟨(1+R)^j*C*‖L‖^i,by positivity,fun r hr p => ?_⟩
  have hd : ContDiff ℝ ∞ (fun q => Function.uncurry f (q+p)) :=
    hf.1.comp (contDiff_id.add contDiff_const)
  change _ * ‖iteratedFDeriv ℝ i ((fun q => Function.uncurry f (q+p)) ∘ L) r‖ ≤ _
  rw [L.iteratedFDeriv_comp_right hd _ (by simp)]
  refine (mul_le_mul_of_nonneg_left (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _)
    (by positivity)).trans ?_
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,← mul_assoc,
    iteratedFDeriv_comp_add_right]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have h₀ : 1+|p.1| ≤ (1+R)*(1+|(L r+p).1|) := by
    change _ ≤ (1+R)*(1+|r.1.1+p.1|)
    have hh := abs_sub (r.1.1+p.1) r.1.1
    rw [add_sub_cancel_left] at hh
    linarith [mul_nonneg hR (abs_nonneg (r.1.1+p.1))]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₀ j)
    (norm_nonneg _)).trans ?_
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb _ _) (by positivity)


end Corner.Orbit
