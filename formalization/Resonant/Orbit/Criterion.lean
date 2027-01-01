module
public import Resonant.Orbit.Vector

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

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {G : Plane → ℂ} {ℓ : Plane → E →L[ℝ] ℂ}

/-- A bounded family of evaluations of a common smooth map, with a phase recording
the spatial weight. -/
def Detect (ℓ : Plane → E →L[ℝ] ℂ) (G : Plane → ℂ) (j : ℕ) :=
  ∃ D : Param → E, ContDiff ℝ ∞ D ∧ ∀ p r,
    ℓ p (D r) = (Complex.I*p.1)^j * phase (p.1*r.2) * G (r.1+p)

lemma Detect.step (hd : Detect ℓ G j) : Detect ℓ G (j+1) := by
  obtain ⟨D,hD,he⟩ := hd
  refine ⟨fun r => fderiv ℝ D r (0,1),(hD.fderiv_right (m := ∞) (by simp)).clm_apply
    contDiff_const,fun p r => ?_⟩
  have h₁ := (hD.differentiable (by simp) r).hasFDerivAt.comp_hasDerivAt r.2
    ((hasDerivAt_const r.2 r.1).prodMk (hasDerivAt_id' r.2))
  have h₂ : HasDerivAt (fun t => ℓ p (D (r.1,t))) (ℓ p (fderiv ℝ D r (0,1))) r.2 :=
    (ℓ p).hasFDerivAt.comp_hasDerivAt _ h₁
  simp_rw [he] at h₂
  have h₃ := ((phase_deriv p.1 r.2).const_mul ((Complex.I*p.1)^j)).mul_const (G (r.1+p))
  simpa only [pow_succ,mul_assoc] using h₂.unique h₃

lemma Detect.all (hd : Detect ℓ G 0) (j : ℕ) : Detect ℓ G j := by
  induction j with
  | zero => exact hd
  | succ j ih => exact ih.step

lemma Detect.smooth (hd : Detect ℓ G 0) : ContDiff ℝ ∞ G := by
  obtain ⟨D,hD,he⟩ := hd
  have ht : G = fun q => ℓ 0 (D (q,0)) := by
    funext q
    simp [he,phase_zero]
  rw [ht]
  exact (ℓ 0).contDiff.comp (hD.comp (contDiff_id.prodMk contDiff_const))

lemma Detect.estimate (hd : Detect ℓ G 0) (hl : ∀ p, ‖ℓ p‖ ≤ 1) (i j : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ p, |p.1|^j * ‖iteratedFDeriv ℝ i G p‖ ≤ C := by
  obtain ⟨D,hD,he⟩ := hd.all j
  let U := fun q : Plane => D (q,0)
  have hU : ContDiff ℝ ∞ U := hD.comp (contDiff_id.prodMk contDiff_const)
  refine ⟨‖iteratedFDeriv ℝ i U 0‖,norm_nonneg _,fun p => ?_⟩
  have hg : ContDiff ℝ ∞ (fun q => G (q+p)) := hd.smooth.comp (contDiff_id.add contDiff_const)
  have hh : ℓ p ∘ U = (Complex.I*p.1)^j • (fun q => G (q+p)) := by
    funext q
    simp [U,he,phase_zero]
  have hb := (ℓ p).norm_iteratedFDeriv_comp_left (x := 0) (n := i) hU.contDiffAt (by simp)
  rw [hh,iteratedFDeriv_const_smul_apply (hg.contDiffAt.of_le (by simp)),norm_smul,
    norm_pow,norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,one_mul,
    iteratedFDeriv_comp_add_right,zero_add] at hb
  exact hb.trans (mul_le_of_le_one_left (by positivity) (hl p))

theorem Detect.rapid (hd : Detect ℓ G 0) (hl : ∀ p, ‖ℓ p‖ ≤ 1)
    (hp : ∀ z, Function.Periodic (fun x => G (z,x)) period) : rapidWave (Function.curry G) := by
  refine ⟨hd.smooth,hp,fun i j => ?_⟩
  obtain ⟨A,hA,ha⟩ := hd.estimate hl i 0
  obtain ⟨B,hB,hb⟩ := hd.estimate hl i j
  refine ⟨2^j*(A+B)+1,by positivity,fun z x => ?_⟩
  have h₀ := ha (z,x)
  rw [pow_zero,one_mul] at h₀
  change _ * ‖iteratedFDeriv ℝ i G (z,x)‖ ≤ _
  rcases le_total |z| 1 with hz|hz
  · refine (mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith : 1+|z| ≤ 2) j) h₀
      (norm_nonneg _) (by positivity)).trans ?_
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hB) (by positivity)).trans
      (le_add_of_nonneg_right zero_le_one)
  · refine (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by linarith : 1+|z| ≤ 2*|z|) j) (norm_nonneg _)).trans ?_
    rw [mul_pow,mul_assoc]
    exact (mul_le_mul_of_nonneg_left ((hb (z,x)).trans (le_add_of_nonneg_left hA))
      (by positivity)).trans (le_add_of_nonneg_right zero_le_one)


end Corner.Orbit
