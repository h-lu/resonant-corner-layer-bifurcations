module
public import Resonant.Gauge.Scaled
public import Resonant.Reference.Modes

@[expose] public noncomputable section
namespace Corner.Gauge
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Outside RefBuild Mobile Shore Sample NormalODE
variable {ι κ X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {x : X} {f : X → Y} {g : Y → Z} {a : ι → X} {F : ι → X → Y}
  {G : ι → Y → Z} {H : ι → X → Z} {w : ι → ℝ} {i j k n : ℕ} {C D : ℝ}
variable {m l : ℤ} {W H : ι → X → Line} {V : X → Line} {O K : Set X} {s t : ℝ}


variable {U : Line} {A : ι → X → ℝ}

lemma mode_bound (h : Modes U) (k : ℕ) :
    ∃ C > 0, ∀ s : ℝ, 0 ≤ s → (1+|s|)^k * |iteratedDeriv k U s| ≤ C := by
  obtain ⟨C,hC,hc⟩ := (h.iter k).bounded
  have hm : Modes (fun s => s^k * iteratedDeriv k U s) := by
    cases k with
    | zero => simpa using h
    | succ j => simp only [iteratedDeriv_succ]; exact (h.iter j).weighted _
  obtain ⟨D,hD,hd⟩ := hm.bounded
  refine ⟨2^k * max C D,by positivity,fun s hs => ?_⟩
  rw [abs_of_nonneg hs]
  rcases le_total s 1 with hl|hl
  · exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) _)
      ((hc s hs).trans (le_max_left ..)) (by positivity) (by positivity)
  have hb := hd s hs
  rw [abs_mul,abs_pow,abs_of_nonneg hs] at hb
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (show 1+s ≤ 2*s by linarith) k) (abs_nonneg _)).trans ?_
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb.trans (le_max_right ..)) (by positivity)

lemma mode_sample (h : Modes U) (hp : ∀ i, 0 ≤ A i (a i))
    (ha : Tame a (fun i z => A i z / (1+|A i (a i)|))) :
    Tame a (fun i z => U (A i z)) := by
  let r := fun i => 1+|A i (a i)|
  let f := fun i z => A i z / r i
  let g := fun i t => U (r i*t)
  have he (i z) : r i*f i z = A i z := mul_div_cancel₀ _ (by unfold r; positivity)
  have hg : Tame (fun i => f i (a i)) g := by
    refine ⟨fun i => (h.reg.comp (contDiff_const.mul contDiff_id)).contDiffAt,fun k => ?_⟩
    obtain ⟨C,hC,hb⟩ := mode_bound h k
    refine ⟨C,hC,fun i => ?_⟩
    unfold g
    simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs,
      iteratedDeriv_comp_const_mul (h.reg.of_le (by simp)),he,abs_mul,abs_pow,
      abs_of_pos (show 0 < r i by unfold r; positivity)]
    exact hb _ (hp i)
  exact (hg.comp (F := f) ha).congr fun i => .of_forall fun z =>
    congrArg U (he i z).symm

end Corner.Gauge
