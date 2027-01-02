module
public import Resonant.Reference.SubtractCut
public import Resonant.Reference.Observe

@[expose] public noncomputable section
namespace Corner.RefBuild
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y e : E N} {r h s t σ a b : ℝ} {i j k l n : ℕ}
variable {m : Mode} {F G : TraceFn N} {w u : ℝ → Line} {o : Letter N} {z : Coord N}
open NormalODE Outside Physical
variable {T : Collar d} {v : Normal} {W : Coeff N} {D : Set (E N)}
    {f g : Family N} {χ : Line} {P Q : E N × ℝ → Line} {p q : ℤ} {c : ℝ}

def physicalRate := (fun (h _ : ℝ) => h^2) * fall

lemma rate_abs (hh : 0 < h) (r : ℝ) :
    |physicalRate h r| = h^3 / (h+|r|) := by
  simp only [physicalRate,Pi.mul_apply,fall,abs_div r h,abs_of_pos hh]
  rw [abs_of_pos (by positivity)]
  field_simp

lemma physical_enlarge (hd : Geometry d) (σ : ℝ) (hi : 3 ≤ i) :
    smaller d (.trace σ) (fun (h _ : ℝ) => h^i) physicalRate := by
  have hr := hd.tube.1
  refine ⟨1+d.r₀,by positivity,?_⟩
  filter_upwards [small] with h hh r hs
  have hh' := hh.1
  rw [rate_abs hh.1,abs_pow,abs_of_pos hh.1,← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm]
  exact mul_le_mul (add_le_add hh.2.le hs.1)
    (pow_le_pow_of_le_one hh.1.le hh.2.le hi) (by positivity) (by positivity)

lemma rate_q (hd : Geometry d) (T : Collar d) :
    ∃ A > 0, ∀ h > 0, ∀ y ∈ d.surface, ∀ r : ℝ, |r| ≤ d.r₀ →
      |physicalRate h r| ≤ A*h^3/(h+|d.q (d.atR y r)|) := by
  obtain ⟨C,hC,hb⟩ := compact_upper (band_compact hd)
    (p := ratio T) (fun _ hz => (ratio_smooth hd T _ (band_region T hz)).continuousAt.continuousWithinAt)
  refine ⟨1+C,by positivity,fun h hh y hy r hr => ?_⟩
  have hx := at_band hd T hy hr
  have hs := band_region T hx
  have hq : h+|d.q (d.atR y r)| ≤ (1+C)*(h+|r|) := by
    rw [ratio_mul hd hs,(T.inverse _ hy _ (hr.trans_lt T.radius)).1,abs_mul,
      abs_of_pos ((ratio_pos hd T).2 _ hs)]
    nlinarith [mul_le_mul_of_nonneg_right (hb _ hx) (abs_nonneg r),abs_nonneg r]
  rw [rate_abs hh,div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ h^3)).trans_eq (by ring)

def traceTerms (T : Collar d) (W : Coeff N) (χ : Line) (σ : ℝ) (k : ℕ) : TraceFn N :=
  powerT 2 * readP (.trace σ) (traceFirst T W χ σ) +
    ∑ i ∈ Finset.Ico 2 (k+1), powerT (i+1) * readP (.trace σ) (via T (W i))

def traceDiff (d : Data N) (T : Collar d) (W : Coeff N) (f : Family N) (χ : Line)
    (σ : ℝ) (k : ℕ) :=
  observe d (.trace σ) (f - inside d T.ρ W k) + traceTerms T W χ σ k

lemma Tube.traceTerms (hw : Tube v d D T W) (hd : Geometry d)
    (hc : Cut χ d.r₀) (hσ : Side σ) (k n : ℕ) :
    Run d (.trace σ) physicalRate n (RefBuild.traceTerms T W χ σ k) := by
  refine ((run_power d (.trace σ) n 2).mul
    (run_fall hd hσ (hw.traceFirst hd hc hσ) n)).add (run_sum ?_)
  intro i hi
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_Ico.mp hi).1
  rw [Nat.add_comm 2 j]
  have hb := run_bounded hd hσ (via_sym hd (hw.bound (j+2) σ hσ)) n
  have ht := (run_power d (.trace σ) n (j+2+1)).mul hb
  rw [mul_one] at ht
  exact ht.relax (physical_enlarge hd σ (by omega))

lemma Preliminary.traceDiff (hf : Preliminary d T W f) (hd : Geometry d)
    (hw : Tube v d D T W) (hc : Cut χ d.r₀) (hσ : Side σ) (n : ℕ) :
    Run d (.trace σ) physicalRate n (RefBuild.traceDiff d T W f χ σ (1+2*n)) := by
  have ht := (hf.inner (1+2*n)).observe_pow (n := n) (i := 3) hd (.trace σ) (by
    unfold expo
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) n])
  exact (ht.relax (physical_enlarge hd σ le_rfl)).add (hw.traceTerms hd hc hσ _ n)


def actualTrace (v : Normal) (d : Data N) (D : Set (E N)) (f : Family N) (χ : Line) :
    TraceFn N := fun z =>
  traceError d (f z.1) z.2.2 z.2.1 - innerTerm v d D χ z.1 z.2.1 z.2.2

lemma trace_series (hd : Geometry d) (W : Coeff N) (hy : y ∈ d.surface)
    (hr : |r| < T.R) (hk : 1 ≤ k) (h σ : ℝ) :
    h * innerSum T.ρ W k h (d.atR y r) =
      h * (W 0 (d.atR y r) (r/h) + h * W 1 (d.atR y r) (r/h)) +
      (∑ i ∈ Finset.Ico 2 (k+1), powerT (i+1) * readP (.trace σ) (via T (W i)) : TraceFn N) (h,y,r) := by
  rw [innerSum,(T.inverse _ hy _ hr).1,trunc,Finset.mul_sum,
    Finset.sum_Ico_eq_sub _ (Nat.succ_le_succ hk),Pi.sub_apply]
  simp only [Finset.sum_apply,Pi.mul_apply,powerT,
    show ∀ i, readP (.trace σ) (via T (W i)) (h,y,r) = W i (d.atR y r) (r/h) from
      fun i => congrFun (via_value hd T hy (W i) r) _,Finset.sum_range_succ (n := 1),
    Finset.sum_range_one,value,pow_succ,pow_zero,one_mul,← mul_assoc,mul_comm h (h^_)]
  ring

lemma Tube.trace_eq (hw : Tube v d D T W) (hd : Geometry d) (hD : Label d D)
    (hc : Cut χ d.r₀) (hσ : Side σ) (hk : 1 ≤ k) (f : Family N) (hy : y ∈ d.surface)
    (hr : |r| ≤ d.r₀) (hs : 0 ≤ σ*r) (hh : 0 < h) :
    actualTrace v d D f χ (h,y,r) = traceDiff d T W f χ σ k (h,y,r) := by
  have hR := hr.trans_lt T.radius
  have ht := trace_series hd W hy hR hk h σ
  have he := hw.first_value hd hD hc hy hR hσ hs hh
  rw [traceDiff,Pi.add_apply,RefBuild.traceTerms,Pi.add_apply,Pi.mul_apply]
  change _ = (f h (d.atR y r) - inside d T.ρ W k h (d.atR y r)) +
    (h^2 * RefBuild.traceFirst T W χ σ (y,r) (r/h) + _)
  rw [inside,ht,he]
  simp only [actualTrace,traceError]
  ring

end Corner.RefBuild
