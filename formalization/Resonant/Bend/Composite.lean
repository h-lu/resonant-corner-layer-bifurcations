module
public import Resonant.Bend.Field

@[expose] public noncomputable section
namespace Corner.Bend
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Outside RefBuild Mobile Shore Sample NormalODE
variable {ι κ X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {x : X} {f : X → Y} {g : Y → Z} {a : ι → X} {F : ι → X → Y}
  {G : ι → Y → Z} {H : ι → X → Z} {w : ι → ℝ} {i j k n : ℕ} {C : ℝ}
open Gauge Lens OuterPath Weave FirstTrace Plumb Physical
variable {q : ι → ℝ} {U : ι → X → ℝ} {B : ι → X → ℝ} {V : ι → Y → ℝ}
variable {N : ℕ} {M : Setup N} {b : ι → Probe M} {L A : ℝ}
    {p : Probe M} {u : Piece N} {v : Normal} {P : Product M v}
    {y : E N} {s r t h : ℝ} {R : Set (E N)}
variable {z n₀ : E N} {D₀ : Set (E N)}
variable {m : ℤ} {l : ℕ} {fast : Bool}
open Reading Reading.SectionPoint
open Reading.Survey
variable {σ : ℝ} {d : Data N} {c : Sample.Path N}


lemma size_bound (M : Setup N) :
    ∃ B > 0, ∀ d ∈ M.P.S, ∀ y ∈ d.surface, ∀ r : ℝ, |r| ≤ d.r₀ → ∀ h ∈ Set.Ioc (0:ℝ) 1,
      sizeAt h (r/h) ≤ B*h^3/(h+|d.q (d.atR y r)|) := by
  obtain ⟨C,hC,hc⟩ := ratio_bounds M.P.compact 0
  obtain ⟨G,hG,hg⟩ := gaps M.P.compact 0
  refine ⟨(1+C)+(1+G),by positivity,fun d hd y hy r hr h hh => ?_⟩
  have hp := hh.1
  have hv := M.P.compact.1 _ hd
  let T := canonical hv
  have hx := at_band hv T hy hr
  have hs := band_region T hx
  have ht := hc d hd T _ hx
  have hu := hg d hd _ hx.1
  rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at ht hu
  have hq : h+|d.q (d.atR y r)| ≤ (1+C)*(h+|r|) := by
    rw [ratio_mul hv hs,(T.inverse _ hy _ (hr.trans_lt T.radius)).1,abs_mul]
    nlinarith [mul_le_mul_of_nonneg_right ht (abs_nonneg r),abs_nonneg r]
  have he : h^2 * br (-1) (r/h) = h^3/(h+|r|) := by
    simp only [br,zpow_neg,zpow_one,abs_div,abs_of_pos hp]
    field_simp
  rw [sizeAt,he,add_mul (1+C),add_div]
  apply add_le_add
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact (mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ h^3)).trans_eq (by ring)
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact mul_le_mul_of_nonneg_right (add_le_add hh.2 hu) (by positivity)

lemma composite (P : Product M v) (hv : Calibrated v) :
    UniformComposite v M.P.S M.P.Y P.U M.χ M.χb M.r := by
  refine ⟨?_,Verge.wall_estimate P hv,Verge.exterior_estimate P hv⟩
  intro i j
  obtain ⟨C,hC,hb⟩ := trace_bound P hv i j
  obtain ⟨B,hB,he⟩ := size_bound M
  refine ⟨C*B,by positivity,?_⟩
  filter_upwards [RefBuild.small] with h hh d hd D hD y hy r hr
  let p : Survey M := ⟨d,hd,D,hD,y,hy,h,hh.1,hh.2.le,r/h,r,
    (mul_div_cancel₀ _ hh.1.ne').symm,hr.le⟩
  refine Gauge.relax (hb p) ?_
  exact (mul_le_mul_of_nonneg_left (he d hd y hy r hr.le h ⟨hh.1,hh.2.le⟩) hC.le).trans_eq
    (by rw [← mul_div_assoc,← mul_assoc])


end Corner.Bend
