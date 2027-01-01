module
public import Resonant.ShapeOrbit.Extension

@[expose] public noncomputable section
namespace Corner.ShapeOrbit
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open ShapeODE (Plane Profile Sector Growing joint)
open ShapePulse (Light Pulse)
open ShapeAmp
open Orbit (Param action)
variable {v : Normal} {P : Revolution} {K I : Set ℝ}
  {a b h t x z r s c C ρ ε δ k : ℝ} {l m n j i : ℕ} {p : Plane}
  {F G U V : Profile} {m₀ : ℤ} {B : ShapeStrip.Block v P}
  {A E : Plane → Wave} {α β : ℂ} {f g w u : Wave} {d : Plane → ℂ}

abbrev Coords := ShapeODE.Point × ℝ

def factor (z : ℝ) (r : Coords) := ((1+z^2 : ℝ) : ℂ) * phase (z*r.2)

def travel (F : Profile) (p : Plane) (r : Coords) : ℂ :=
  joint F (r.1+(0,p))

lemma factor_smooth (z : ℝ) : ContDiff ℝ ∞ (factor z) :=
  contDiff_const.mul (Orbit.phase_smooth.comp (contDiff_const.mul contDiff_snd))

lemma travel_smooth (hf : Pulse univ F) (p : Plane) : ContDiff ℝ ∞ (travel F p) :=
  Complex.ofRealCLM.contDiff.comp ((smooth hf).comp (contDiff_fst.add contDiff_const))

lemma fac_bound (z : ℝ) (i : ℕ) (r : Coords) :
    ‖iteratedFDeriv ℝ i (factor z) r‖ ≤
      ‖ContinuousLinearMap.snd ℝ ShapeODE.Point ℝ‖^i * (1+|z|)^(i+2) := by
  let L := ContinuousLinearMap.snd ℝ ShapeODE.Point ℝ
  have hd : ContDiff ℝ ∞ (fun t => phase (z*t)) :=
    Orbit.phase_smooth.comp (contDiff_const.mul contDiff_id)
  change ‖iteratedFDeriv ℝ i (((1+z^2:ℝ):ℂ) • ((fun t => phase (z*t)) ∘ L)) r‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply ((hd.comp L.contDiff).contDiffAt.of_le (by simp)),
    norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    L.iteratedFDeriv_comp_right hd _ (by simp)]
  refine (mul_le_mul_of_nonneg_left (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _)
    (by positivity)).trans ?_
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv,Orbit.phase_it,norm_mul,norm_pow,Complex.norm_I,
    Complex.norm_real,Real.norm_eq_abs,Orbit.phase_norm,one_mul,mul_one]
  rw [mul_comm _ (‖L‖ ^ i),mul_left_comm,pow_add,mul_comm (1+z^2)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul
    (pow_le_pow_left₀ (abs_nonneg z) (by linarith) i)
    (by nlinarith [sq_abs z,abs_nonneg z]) (by positivity) (by positivity)) (by positivity)

lemma trav_bound (hf : Pulse univ F) {R : ℝ} (hR : 0 ≤ R) (i j : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ r : Coords, |r.1.1| ≤ R → |r.1.2.1| ≤ R → ∀ p : Plane,
    (1+|p.1|)^j * ‖iteratedFDeriv ℝ i (travel F p) r‖ ≤ C := by
  let L := ContinuousLinearMap.fst ℝ ShapeODE.Point ℝ
  obtain ⟨C,hC,hb⟩ := hf.estimate isOpen_univ
    (subset_univ (Icc (-R) R)) isCompact_Icc i j
  refine ⟨(1+R)^j*C*‖L‖^i,by positivity,fun r hs hr p => ?_⟩
  have hd : ContDiff ℝ ∞ (fun q : ShapeODE.Point => joint F (q+(0,p))) :=
    (smooth hf).comp (contDiff_id.add contDiff_const)
  change _ * ‖iteratedFDeriv ℝ i (Complex.ofRealLI ∘ ((fun q : ShapeODE.Point => joint F (q+(0,p))) ∘ L)) r‖ ≤ _
  rw [Complex.ofRealLI.norm_iteratedFDeriv_comp_left (hd.comp L.contDiff).contDiffAt (by simp),
    L.iteratedFDeriv_comp_right hd _ (by simp)]
  refine (mul_le_mul_of_nonneg_left (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _)
    (by positivity)).trans ?_
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,← mul_assoc,
    iteratedFDeriv_comp_add_right]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have h₀ : 1+|p.1| ≤ (1+R)*(1+|(L r+(0,p)).2.1|) := by
    change _ ≤ (1+R)*(1+|r.1.2.1+p.1|)
    have hh := abs_sub (r.1.2.1+p.1) r.1.2.1
    rw [add_sub_cancel_left] at hh
    linarith [mul_nonneg hR (abs_nonneg (r.1.2.1+p.1))]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₀ j)
    (norm_nonneg _)).trans ?_
  rw [mul_pow,mul_assoc]
  have hk : (L r+(0,p)).1 ∈ Icc (-R) R := by
    rw [Prod.fst_add,add_zero]
    exact abs_le.mp hs
  exact mul_le_mul_of_nonneg_left (hb _ hk _ _) (by positivity)

end Corner.ShapeOrbit
