module
public import Resonant.Physical.Cutoffs
public import Resonant.Physical.Parts

/-! Green's identity for all the R2 Sobolev jets and the forward
classical-to-weak implication for the weighted physical modes. -/
public noncomputable section
namespace Corner.Physical
open MeasureTheory Filter Set Topology Metric TopologicalSpace
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false
variable {N : ℕ} {d : Data N} {u b : Field N} {f : PhysicalJet N}
  {U : Family N} {h l : ℝ} {c : Line}

lemma green (hd : Geometry d) (hu : ClassicalField d u) (hf : SobolevOne d f) :
    (∫ x in d.Ω, Lap u x * f.val x + ⟪gradient u x,f.grad x⟫) = 0 := by
  obtain ⟨F,hF,h⟩ := cutoffs hd hu
  obtain ⟨C,hC,hb⟩ := hF.2.2.2
  let g x := Lap u x * f.val x + ⟪gradient u x,f.grad x⟫
  let G (n : ℕ) (x : E N) := F n x * g x + fderiv ℝ (F n) x (gradient u x) * f.val x
  have hG (n : ℕ) : Integrable (G n) (volume.restrict d.Ω) ∧ (∫ x in d.Ω, G n x) = 0 :=
    parts_cutoff hd hf hu.1 (hF.1 n) (h n).1 (h n).2
  have := hd.finite
  have ht : Tendsto (fun n => ∫ x in d.Ω, G n x) atTop (𝓝 (∫ x in d.Ω, g x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => |g x| + C * |f.val x|)
      (fun n => (hG n).1.aestronglyMeasurable)
      ((int_green hd hu.1 hf).abs.add ((hf.1.integrable (by norm_num)).abs.const_mul C))
      (fun n => ?_) ?_
    · filter_upwards [ae_restrict_mem hd.isOpen.measurableSet] with x hx
      rw [Real.norm_eq_abs]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul,abs_of_nonneg (hF.2.1 n x).1]
      exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) (hF.2.1 n x).2)
        (mul_le_mul_of_nonneg_right (hb n x hx) (abs_nonneg _))
    · filter_upwards [ae_restrict_mem hd.isOpen.measurableSet] with x hx
      apply tendsto_const_nhds.congr'
      filter_upwards [hF.2.2.1 x hx] with n hn
      simp [G,hn.fderiv_eq,hn.eq_of_nhds]
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' (Eventually.of_forall
    (fun n => (hG n).2.symm)))

lemma forward (hd : Geometry d) (hh : 0 < h) (hb : Smooth d.closed b)
    (hpos : ∀ x ∈ d.closed, 0 < b x) (hm : WMode d U b c h l u) :
    WeakMode d U b c h l (fieldJet u) := by
  have hu := hm.1
  obtain ⟨w,hw⟩ := classical hd (f := u) fun x hx => (hu.1 x hx).of_le (by decide)
  refine ⟨hw.sobolev,hm.2.1,fun f hf => ?_⟩
  have h₁ : Integrable (fun x => c h * h^2 * (Lap u x * f.val x + ⟪gradient u x,f.grad x⟫))
      (volume.restrict d.Ω) := (int_green hd hu.1 hf).const_mul _
  have h₂ : Integrable (fun x => l * (c h / b x ^ 2 * f.val x * u x)) (volume.restrict d.Ω) := by
    have hw' : ContinuousOn (fun x => c h / b x ^ 2 * u x) d.closed :=
      (continuousOn_const.div ((show ContinuousOn b d.closed from
        fun x hx => (hb x hx).continuousAt.continuousWithinAt).pow 2) (fun x hx => pow_ne_zero _ (hpos x hx).ne')).mul
        (fun x hx => (hu.1 x hx).continuousAt.continuousWithinAt)
    have hi := (mem_of_continuous hd hw').integrable_mul hf.1
    refine (hi.const_mul l).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.mul_apply]
    ring
  rw [neumannForm,weighted,← integral_const_mul,← integral_const_mul]
  calc
    _ = ∫ x in d.Ω, c h * h^2 * (Lap u x * f.val x + ⟪gradient u x,f.grad x⟫)
        + l * (c h / b x ^ 2 * f.val x * u x) := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem hd.isOpen.measurableSet] with x hx
      have hbx := (hpos x (subset_closure hx)).ne'
      have eq := hm.2.2 x hx
      simp only [Tphys,P,Lin] at eq
      simp only [fieldJet, Z, real_inner_comm (f.grad x) (gradient u x)]
      field_simp at eq ⊢
      linear_combination c h * f.val x * eq
    _ = _ := by rw [integral_add h₁ h₂,integral_const_mul,green hd hu hf,mul_zero,zero_add]; rfl

lemma mode_iff : Mode d h (U h) l u ↔ WMode d U 1 1 h l u := by
  simp [Mode,WMode,Tphys,weighted,Pairing]

lemma count_iff (S : Set ℝ) (n : ℕ) :
    Count d h (U h) S n ↔ WCount d U 1 1 h S n := by
  simp only [Count,WCount,mode_iff,weighted,Pi.one_apply,one_pow,div_one,one_mul,Pairing]

end Corner.Physical
