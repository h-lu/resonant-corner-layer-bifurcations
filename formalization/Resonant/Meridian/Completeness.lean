module
public import Resonant.Meridian.Sections

@[expose] public noncomputable section
namespace Corner.Meridian
open Set Filter Topology MeasureTheory
open scoped ContDiff Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {f g w u : Wave} {U V W : WaveJet} {M : Cylinder} {v : Normal}
  {a b c h z x t ε : ℝ} {s : ℂ} {i j k m n : ℕ} {p q : ℝ × ℝ}

variable {y y' w₀ : H}
variable {F G : Line} {d e : ℝ → ℂ} {l r : ℤ}
variable {L : Ladder}


abbrev Index := ℕ × ℤ

def basisFn (L : Ladder) (q : Index) := tensor (L.φ q.1) (harm q.2)
def vector (L : Ladder) (q : Index) : H := rep (basisFn L q)

lemma test (L : Ladder) (q : Index) : rapidWave (basisFn L q) :=
  tensor_rapid (L.smooth _) (L.tail _) (harm_smooth _) (harm_periodic _)

lemma vector_rep (L : Ladder) (q : Index) : Rep (vector L q) (basisFn L q) :=
  read (mem (test L q))

lemma pair (L : Ladder) (q : Index) (hf : Rep y f) :
    ⟪vector L q,y⟫_ℂ = ∫ z, (L.φ q.1 z : ℂ) * coeff f q.2 z := by
  have ht := vector_rep L q
  rw [ht.scalar hf,integral_pair ht.mem hf.mem,mul_div_cancel₀ _ period_ne]
  have hi := prod_int ht.mem hf.mem
  unfold meridianMeasure at *
  rw [integral_prod _ hi]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  simp only [coeff]
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  simp only [Function.uncurry,prod,basisFn,tensor,Pi.mul_apply,axial,angular,star_mul',
    Complex.star_def,Complex.conj_ofReal,mul_assoc]

lemma coeff_eq (L : Ladder) (q : Index) (l : ℤ) (z : ℝ) :
    coeff (basisFn L q) l z = (L.φ q.1 z:ℂ) * if l = q.2 then (period:ℂ) else 0 := by
  rw [← harm_orth,← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  exact mul_left_comm _ _ _

lemma vector_inner (L : Ladder) (q r : Index) :
    ⟪vector L q,vector L r⟫_ℂ = if q = r then (period:ℂ) else 0 := by
  rw [pair L q (vector_rep L r)]
  simp_rw [coeff_eq,← mul_assoc,← Complex.ofReal_mul]
  rw [integral_mul_const,integral_complex_ofReal,L.normal]
  simp only [Prod.ext_iff]
  split_ifs <;> simp_all

lemma wave_zero (hf : WaveL2 f) (h : ∀ᵐ z, f z =ᵐ[circleMeasure] 0) : WaveEqual f 0 := by
  have hi := hf.integrable_norm_pow (by decide)
  refine (show (fun p => ‖Function.uncurry f p‖^2) =ᵐ[meridianMeasure] 0 from ?_).mono ?_
  · rw [← integral_eq_zero_iff_of_nonneg (fun p => sq_nonneg _) hi]
    unfold meridianMeasure at *
    rw [integral_prod _ hi]
    apply integral_eq_zero_of_ae
    filter_upwards [h] with z hz
    apply integral_eq_zero_of_ae
    filter_upwards [hz] with x hx
    simp [Function.uncurry,hx]
  · intro p hp
    simpa [Function.uncurry] using hp

theorem total (L : Ladder) (ho : ∀ q, ⟪vector L q,y⟫_ℂ = 0) : y = 0 := by
  have hf := Rep.view y
  have hc (l : ℤ) : coeff (view y) l =ᵐ[volume] 0 := by
    apply L.total (coeff_mem hf.mem l)
    intro i
    exact (pair L (i,l) hf).symm.trans (ho _)
  suffices WaveEqual (view y) 0 from (hf.congr this).eq Rep.zero
  apply wave_zero hf.mem
  filter_upwards [slices hf.mem,ae_all_iff.mpr hc] with z hz ha
  exact harm_total hz ha


end Corner.Meridian
