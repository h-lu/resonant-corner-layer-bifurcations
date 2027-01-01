module
public import Resonant.Control.Interval

@[expose] public noncomputable section
namespace Corner.Control
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 420000
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {F G : Controls → X} {A : Controls → X →L[ℝ] Y} {U : Controls → Y}
  {a b c C K L h : ℝ} {H : ℕ → ℝ} {n i : ℕ}
  {f g : ℕ → Controls → X} {u : ℕ → Controls → Y} {T : ℕ → Controls → X →L[ℝ] Y}
open Directional
variable {t r x y p q : ℝ} {I : Set ℝ} {m : ℝ → Line}
  {P : ℕ → Controls → Line} {hh : Down H}

lemma inside (hh : Down H) (h : p ≤ q) :
    ∀ᶠ i in atTop, ∀ t : ℝ, |t| ≤ H i^q → t ∈ timeBox (H i) p := by
  filter_upwards [hh.2.2.eventually (gt_mem_nhds zero_lt_one)] with i hi t ht
  exact abs_le.mp (ht.trans (Real.rpow_le_rpow_of_exponent_ge (hh.1 i) (le_of_lt hi) h))

lemma width (hh : Down H) (hC : 0 < C) (hq : C < q) :
    Tendsto (fun i => (1+C*H i^(-C))*H i^q) atTop (𝓝 0) := by
  have h₁ : 0 < q := hC.trans hq
  have h₂ : 0 < -C+q := by linarith
  have ht := ((RankOne.centers hh).rpow h₁).add (((RankOne.centers hh).rpow h₂).const_mul C)
  rw [mul_zero,add_zero] at ht
  refine ht.congr' (Eventually.of_forall fun i => ?_)
  change H i ^ q + C*H i ^ (-C+q) = _
  rw [Real.rpow_add (hh.1 i)]
  ring

lemma Interval.window (hP : Interval hh p P) (n : ℕ)
    (hc : Vanishing (fun i r => iteratedDeriv n (P i r) 0 + b)) :
    ∀ᶠ q : ℝ in atTop, ∀ ε > (0:ℝ), ∀ᶠ i in atTop, ∀ t : ℝ, |t| ≤ H i^q →
      Bound (fun r => iteratedDeriv n (P i r) t + b) ε := by
  obtain ⟨C,hC,hd⟩ := hP.drift n
  filter_upwards [eventually_ge_atTop p,eventually_gt_atTop C] with q hp hq ε hε
  filter_upwards [hd,hc _ (half_pos hε),inside hh hp,
    (width hh hC hq).eventually (gt_mem_nhds (half_pos hε))] with i hi hj hk hl t ht
  have h₀ := hh.1 i
  have he := hi t (hk t ht) 0 (hk 0 (by rw [abs_zero]; positivity))
  rw [sub_zero] at he
  have hf := he.mono ((mul_le_mul_of_nonneg_left ht (by positivity :
    0 ≤ 1+C*H i^(-C))).trans (le_of_lt hl))
  rw [← add_halves ε]
  refine (hf.add hj).congr fun r u _ _ => Eventually.of_forall fun a => ?_
  ring


end Corner.Control
