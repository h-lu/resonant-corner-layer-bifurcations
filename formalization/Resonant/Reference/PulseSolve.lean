module
public import Resonant.Reference.Modes

@[expose] public noncomputable section
namespace Corner.RefBuild
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
variable {V U Y Z : Line} {s t a b c : ℝ} {i j k : ℕ}

def transport (b : ℝ) (V : Line) := deriv V + b • V

lemma transport_pulse (ha : 1 ≤ a) (b : ℝ) (k : ℕ) :
    ∃ V, Modes V ∧ transport b V = pulse a k := by
  by_cases h : b = a
  · subst b
    refine ⟨_,Modes.scale ((k+1:ℝ)⁻¹) (Modes.wave _ ha (k+1)),?_⟩
    rw [transport,deriv_scale _ (Modes.wave _ ha _).diff,pulse_next]
    ext t
    simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    have hk : (k:ℝ)+1 ≠ 0 := by positivity
    field_simp
    ring
  have hne := sub_ne_zero.mpr h
  induction k with
  | zero =>
    refine ⟨_,Modes.scale ((b-a)⁻¹) (Modes.wave _ ha 0),?_⟩
    rw [transport,deriv_scale _ (Modes.wave _ ha _).diff,pulse_zero]
    ext t
    simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    field_simp
    ring
  | succ k ih =>
    obtain ⟨W,hW,he⟩ := ih
    have hm := (Modes.wave _ ha (k+1)).add (Modes.scale (-(k+1:ℝ)) hW)
    refine ⟨_,Modes.scale ((b-a)⁻¹) hm,?_⟩
    rw [transport,deriv_scale _ hm.diff,
      deriv_sum (Modes.wave _ ha _).diff (Modes.scale _ hW).diff,
      deriv_scale _ hW.diff,pulse_next,← he]
    ext t
    simp only [transport,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    field_simp
    ring

lemma Modes.transport_inv (h : Modes U) (hb : b ≠ 0) :
    ∃ V, Modes V ∧ transport b V = U := by
  induction h with
  | one =>
    refine ⟨_,Modes.const b⁻¹,?_⟩
    ext
    simp [transport,hb]
  | wave a ha k => exact transport_pulse ha _ k
  | add _ _ hi hj =>
    obtain ⟨V,hv,he⟩ := hi
    obtain ⟨W,hw,he'⟩ := hj
    refine ⟨_,hv.add hw,?_⟩
    rw [transport,deriv_sum hv.diff hw.diff,smul_add,← he,← he',transport,transport]
    abel
  | scale c _ hi =>
    obtain ⟨V,hv,he⟩ := hi
    refine ⟨_,Modes.scale c hv,?_⟩
    rw [transport,deriv_scale _ hv.diff,smul_comm b c,← he,transport,smul_add]

def helm (V : Line) := V - iteratedDeriv 2 V

lemma Modes.solve (h : Modes U) : ∃ V, Modes V ∧ helm V = U := by
  obtain ⟨Z,hz,h1⟩ := (Modes.scale (-1) h).transport_inv (b := -1) (by norm_num)
  obtain ⟨V,hv,h2⟩ := hz.transport_inv (b := 1) one_ne_zero
  refine ⟨V,hv,?_⟩
  rw [← h2,transport,transport,one_smul,deriv_sum hv.der.diff hv.diff,neg_one_smul,neg_one_smul]
    at h1
  rw [helm,iteratedDeriv_succ,iteratedDeriv_one]
  rw [← neg_inj,← h1]
  abel

lemma helm_kernel : helm (pulse 1 0) = 0 := by
  rw [helm,iteratedDeriv_succ,iteratedDeriv_one,pulse_zero,
    deriv_scale _ (Modes.wave 1 le_rfl 0).diff,pulse_zero,neg_one_smul,neg_one_smul,
    neg_neg,sub_self]

lemma pulse_one_deriv : deriv (pulse 1 0) 0 = -1 := by
  rw [pulse_zero]
  simp [pulse]

lemma pulse_linear : pulse 1 1 0 = 0 ∧ deriv (pulse 1 1) 0 = 1 := by
  rw [pulse_next]
  simp [pulse]

end Corner.RefBuild
