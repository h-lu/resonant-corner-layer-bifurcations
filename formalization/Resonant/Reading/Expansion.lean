module
public import Resonant.Reading.Jet

@[expose] public noncomputable section
namespace Corner.Reading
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
open SectionPoint
open Survey


lemma jet_bound (P : Product M v) (hv : Calibrated v) (l i j k : ℕ) :
    ∃ C > 0, ∀ p : Survey M, AlongField p.data (M.P.Y p.data) p.data.surface
      (jetTest P l i k p) (fun f => covNorm p.data f j p.y)
      (C*(p.h^(l+1)*br (l+2) p.s)) :=
  via_sheet (W := fun p : Survey M => p.h^(l+1)*br (l+2) p.s)
    (expanded_bound P hv l) i k (fun _ => rfl) (jet_pull P l i k) (jet_joint P l i k) j

lemma expansion (P : Product M v) (hv : Calibrated v) :
    UniformExpansion M.P.S M.P.Y P.U P.W := by
  intro l i j k
  obtain ⟨C,hC,hb⟩ := jet_bound P hv l i j k
  have ht : ∀ᶠ h in 𝓝[>] (0 : ℝ), Real.sqrt h < M.r := by
    have hh : Real.sqrt 0 < M.r := by simpa using M.pos
    exact (Real.continuous_sqrt.continuousAt.eventually
      (gt_mem_nhds hh)).filter_mono nhdsWithin_le_nhds
  refine ⟨C*2^(l+2),by positivity,?_⟩
  filter_upwards [RefBuild.small,ht] with h hh ht d hd D hD y hy s hs
  have hu : |h*s| ≤ d.r₀ :=
    hs.trans (ht.le.trans (show M.r ≤ d.r₀ by
      linarith [M.pos,show 8*M.r < d.r₀ from (M.fits _ hd).small]))
  refine Gauge.relax (hb ⟨d,hd,D,hD,y,hy,h,hh.1,hh.2.le,s,h*s,rfl,hu⟩) ?_
  change C*(h^(l+1)*br (l+2) s) ≤ _
  have he : br (l+2) s = (1+|s|)^(l+2) := by
    rw [br,← Nat.cast_ofNat (R := ℤ) (n := 2),← Nat.cast_add,zpow_natCast]
  rw [he]
  calc
    _ ≤ C*(h^(l+1)*(2*Real.sqrt (1+s^2))^(l+2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (br_le s) _) (pow_nonneg hh.1.le _)) hC.le
    _ = _ := by rw [mul_pow]; ring


end Corner.Reading
