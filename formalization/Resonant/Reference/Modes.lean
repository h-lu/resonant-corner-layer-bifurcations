module
public import Corner.Normal

@[expose] public noncomputable section
namespace Corner.RefBuild
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
variable {V U Y Z : Line} {s t a b c : ℝ} {i j k : ℕ}

/-- Polynomial times an exponential on the inward half-line. -/
def pulse (a : ℝ) (k : ℕ) : Line := fun s => s^k * Real.exp (-a*s)

inductive Modes : Line → Prop
  | one : Modes 1
  | wave (a : ℝ) (ha : 1 ≤ a) (k : ℕ) : Modes (pulse a k)
  | add {U V : Line} : Modes U → Modes V → Modes (U+V)
  | scale (c : ℝ) {U : Line} : Modes U → Modes (c • U)

lemma Modes.const (c : ℝ) : Modes (fun _ => c) := by
  have h := Modes.scale c Modes.one
  convert h using 1
  ext
  simp

lemma Modes.sub (hu : Modes U) (hv : Modes V) : Modes (U-V) := by
  simpa [sub_eq_add_neg] using hu.add (Modes.scale (-1) hv)

lemma pulse_reg (a : ℝ) (k : ℕ) : ContDiff ℝ ∞ (pulse a k) := by
  unfold pulse
  fun_prop

lemma Modes.reg (h : Modes V) : ContDiff ℝ ∞ V := by
  induction h with
  | one => exact contDiff_const
  | wave _ _ _ => exact pulse_reg _ _
  | add _ _ hi hj => exact hi.add hj
  | scale _ _ hi => exact contDiff_const.smul hi

lemma Modes.diff (h : Modes V) : Differentiable ℝ V := h.reg.differentiable (by simp)

lemma Modes.mul_pulse (h : Modes V) (ha : 1 ≤ a) (k : ℕ) : Modes (pulse a k * V) := by
  induction h with
  | one => simpa using Modes.wave a ha k
  | wave b hb j =>
    have hh : pulse a k * pulse b j = pulse (a+b) (k+j) := by
      ext t
      simp only [Pi.mul_apply,pulse,pow_add,mul_mul_mul_comm (t^k) (Real.exp _),
        ← Real.exp_add,neg_add,add_mul]
    rw [hh]
    exact Modes.wave _ (by linarith) _
  | add _ _ hi hj => rw [mul_add]; exact hi.add hj
  | scale c _ hi => rw [mul_smul_comm]; exact Modes.scale _ hi

lemma Modes.mul (hu : Modes U) (hv : Modes V) : Modes (U*V) := by
  induction hu with
  | one => rwa [one_mul]
  | wave _ ha k => exact hv.mul_pulse ha k
  | add _ _ hi hj => rw [add_mul]; exact hi.add hj
  | scale _ _ hi => rw [smul_mul_assoc]; exact Modes.scale _ hi

lemma pulse_zero (a : ℝ) : deriv (pulse a 0) = (-a) • pulse a 0 := by
  ext t
  have h := ((hasDerivAt_id' t).const_mul (-a)).exp
  unfold pulse
  simpa [mul_comm] using h.deriv

lemma pulse_next (a : ℝ) (k : ℕ) :
    deriv (pulse a (k+1)) = (-a) • pulse a (k+1) + ((k:ℝ)+1) • pulse a k := by
  ext t
  have h := ((hasDerivAt_pow (k+1) t).mul ((hasDerivAt_id' t).const_mul (-a)).exp).deriv
  refine h.trans ?_
  simp [pulse]
  ring

lemma deriv_scale (c : ℝ) (hv : Differentiable ℝ V) : deriv (c • V) = c • deriv V := by
  ext x
  exact ((hv x).hasDerivAt.const_mul c).deriv

lemma deriv_sum (hu : Differentiable ℝ U) (hv : Differentiable ℝ V) :
    deriv (U+V) = deriv U + deriv V := by
  ext x
  exact ((hu x).hasDerivAt.add (hv x).hasDerivAt).deriv

lemma pulse_power (a : ℝ) (k i : ℕ) :
    (fun t => t^i * pulse a k t) = pulse a (i+k) := by
  ext t
  simp [pulse,pow_add,mul_assoc]

lemma Modes.weighted (h : Modes V) (i : ℕ) : Modes (fun t => t^i * deriv V t) := by
  induction h with
  | one =>
    change Modes (fun t => t^i * deriv (fun _ => (1:ℝ)) t)
    simpa using Modes.const 0
  | wave a ha k =>
    cases k with
    | zero =>
      rw [pulse_zero]
      convert Modes.scale (-a) (Modes.wave _ ha i) using 1
      ext
      simp [pulse]
      ring
    | succ k =>
      rw [pulse_next]
      convert (Modes.scale (-a) (Modes.wave _ ha (i+(k+1)))).add
        (Modes.scale (k+1:ℝ) (Modes.wave _ ha (i+k))) using 1
      ext
      simp only [pulse,pow_add,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring
  | add hu hv hi hj =>
    rw [deriv_sum hu.diff hv.diff]
    simpa only [Pi.add_def,mul_add] using hi.add hj
  | scale c hv hi =>
    rw [deriv_scale _ hv.diff]
    convert Modes.scale c hi using 1
    ext
    simp only [Pi.smul_apply,smul_eq_mul]
    ring

lemma Modes.der (h : Modes V) : Modes (deriv V) := by simpa using h.weighted 0
lemma Modes.iter (h : Modes V) (j : ℕ) : Modes (iteratedDeriv j V) := by
  induction j with
  | zero => simpa
  | succ k ih => rw [iteratedDeriv_succ]; exact ih.der


lemma pulse_bound (ha : 1 ≤ a) (k : ℕ) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t → |pulse a k t| ≤ C := by
  have ht := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨b,hb⟩ := eventually_atTop.mp ht
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := 0) (b := b)).exists_bound_of_continuousOn
    (pulse_reg a k).continuous.continuousOn
  refine ⟨max 1 B,lt_max_of_lt_left one_pos,fun t ht => ?_⟩
  rcases le_total t b with hl|hl
  · exact (hB _ ⟨ht,hl⟩).trans (le_max_right ..)
  unfold pulse
  rw [abs_of_nonneg (by positivity)]
  refine le_trans ?_ (le_max_left ..)
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith :
    -a*t ≤ -t)) (pow_nonneg ht k)).trans (le_of_lt (hb t hl))

lemma Modes.bounded (h : Modes V) : ∃ C > 0, ∀ t : ℝ, 0 ≤ t → |V t| ≤ C := by
  induction h with
  | one => exact ⟨1,one_pos,by simp⟩
  | wave a ha k => exact pulse_bound ha k
  | add _ _ hi hj =>
    obtain ⟨C,hC,hi⟩ := hi
    obtain ⟨D,hD,hj⟩ := hj
    exact ⟨C+D,by positivity,fun t ht => (abs_add_le ..).trans (add_le_add (hi _ ht) (hj _ ht))⟩
  | scale c _ hi =>
    obtain ⟨C,hC,hi⟩ := hi
    refine ⟨|c| * C+1,by positivity,fun t ht => ?_⟩
    rw [Pi.smul_apply,smul_eq_mul,abs_mul]
    exact (mul_le_mul_of_nonneg_left (hi _ ht) (abs_nonneg _)).trans
      (le_add_of_nonneg_right zero_le_one)

end Corner.RefBuild
