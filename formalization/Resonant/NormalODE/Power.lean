module
public import Resonant.NormalODE.Ends

@[expose] public noncomputable section
namespace Corner.NormalODE
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {V f g u w : Line} {v : Normal} {a b c r s t δ : ℝ}

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {O K : Set X} {x y e : X} {F G : X → Line} {σ : ℝ} {m n : ℤ} {i j k : ℕ}

variable {p q : X → ℝ}



def step (m : ℤ) (t : ℝ) := Real.smoothTransition (t-1)*t^m
def cap (σ : ℝ) (m : ℤ) (t : ℝ) := step m (σ*t)

lemma step_low (m : ℤ) (ht : t ≤ 1) : step m t = 0 := by
  rw [step,Real.smoothTransition.zero_of_nonpos (by linarith),zero_mul]
lemma step_high (m : ℤ) (ht : 2 ≤ t) : step m t = t^m := by
  rw [step,Real.smoothTransition.one_of_one_le (by linarith),one_mul]

lemma step_inf (m : ℤ) : ContDiff ℝ ∞ (step m) := by
  apply contDiff_iff_contDiffAt.mpr
  intro s
  rcases lt_or_ge s 1 with hs|hs
  · exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      (Eventually.mono (Iio_mem_nhds hs : ∀ᶠ t in 𝓝 s, t ∈ Iio 1) fun t ht => step_low m (le_of_lt ht))
  have hh : ContDiffAt ℝ ∞ (fun x : ℝ => x^m) s := by
    simp_rw [← Real.rpow_intCast]
    exact contDiffAt_id.rpow_const_of_ne (zero_lt_one.trans_le hs).ne'
  exact ((Real.smoothTransition.contDiff (n := ⊤)).contDiffAt.comp (f := fun t : ℝ => t-1)
    s (contDiffAt_id.sub contDiffAt_const)).mul hh

lemma cap_inf (σ : ℝ) (m : ℤ) : ContDiff ℝ ∞ (cap σ m) :=
  (step_inf m).comp (contDiff_const.mul contDiff_id)

lemma cap_rd (_hσ : Side σ) (j : ℕ) (m : ℤ) (s : ℝ) :
    iteratedDeriv j (cap σ m) s =
    σ^j * iteratedDeriv j (step m) (σ*s) :=
  congrFun (iteratedDeriv_comp_const_mul ((step_inf m).of_le (by simp)) σ) s

lemma step_germ (m : ℤ) (ht : 2 < t) : step m =ᶠ[𝓝 t] fun u => u^m :=
  Eventually.mono (Ioi_mem_nhds ht : ∀ᶠ u in 𝓝 t, u ∈ Ioi 2) fun _ hu => step_high m (le_of_lt hu)

lemma step_first (m : ℤ) (ht : 2 < t) : deriv (step m) t = m * t^(m-1) :=
  (step_germ m ht).deriv_eq.trans (deriv_zpow _ _)

lemma step_second (m : ℤ) (ht : 2 < t) :
    iteratedDeriv 2 (step m) t = m * ((m:ℝ)-1) * t^(m-2) := by
  have hd : deriv (step m) =ᶠ[𝓝 t] fun s => m * s^(m-1) :=
    Eventually.mono (Ioi_mem_nhds ht : ∀ᶠ u in 𝓝 t, u ∈ Ioi 2) fun _ hu => step_first m hu
  rw [show 2 = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one,hd.deriv_eq,
    deriv_const_mul_field,deriv_zpow,Int.cast_sub,Int.cast_one,← mul_assoc]
  congr 2
  omega

lemma step_bounds (m : ℤ) (j : ℕ) :
    ∃ c : ℝ, ∀ t : ℝ, 2 < t → iteratedDeriv j (step m) t = c * t^(m-(j:ℤ)) := by
  induction j generalizing m with
  | zero => exact ⟨1,fun t ht => by simp [step_high m ht.le]⟩
  | succ j ih =>
    obtain ⟨c,hc⟩ := ih (m-1)
    refine ⟨(m:ℝ)*c,fun t ht => ?_⟩
    have hd : deriv (step m) =ᶠ[𝓝 t] fun s => m * step (m-1) s := by
      filter_upwards [Ioi_mem_nhds ht] with u hu
      rw [step_first m hu,step_high _ (le_of_lt hu)]
    rw [iteratedDeriv_succ',hd.iteratedDeriv_eq,iteratedDeriv_const_mul_field,hc t ht,
      ← mul_assoc,show m-1-(j:ℤ) = m-((j+1:ℕ):ℤ) by omega]

lemma cap_symbol (O : Set X) (hσ : Side σ) (m : ℤ) :
    Symbol O σ m (fun _ => cap σ m) := by
  intro j
  have hs : ContDiff ℝ ∞ (iteratedDeriv j (cap σ m)) := by
    induction j with
    | zero => simpa using cap_inf σ m
    | succ j ih =>
      rw [iteratedDeriv_succ]
      exact (ih.of_le (by simp : (∞ : ℕ∞ω)+1 ≤ ∞)).deriv'
  refine free (f := iteratedDeriv j (cap σ m)) hs ?_
  obtain ⟨c,hc⟩ := step_bounds m j
  refine ⟨|c|+1,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (2:ℝ)] with t ht
  rw [cap_rd hσ,hσ.twice,hc _ ht,abs_mul,abs_pow,hσ.abs,one_pow,one_mul,abs_mul,
    abs_of_pos (zpow_pos (by linarith : 0 < t) _)]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
lemma cap_vanish (O : Set X) (hσ : Side σ) (m : ℤ) :
    Agree O σ 0 (fun _ => cap (-σ) m) := by
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht x _
  rw [cap,neg_mul,hσ.twice,step_low _ (by linarith)]
  rfl


end Corner.NormalODE

